#include "gl64.cuh"

// One 512-thread CTA per D0 polynomial or one warp per D1 polynomial.
// Each team owns one in-place transform buffer, including during descent.
template<int T>
DEVICE void sync_team() {
    if constexpr(T==32) __syncwarp();
    else __syncthreads();
}

template<bool Inverse>
DEVICE void butterfly(F &a, F &b, F w) {
    if constexpr(Inverse) b=mul(b,w);
    F d=sub(a,b);
    a=add(a,b);
    b=Inverse ? d : mul(d,w);
}

// Natural -> bit reversed DIF, or the unnormalised inverse DIT. Two
// adjacent stages share a load, a store and a barrier. Odd logs leave
// one final radix-2 stage, at opposite ends of the two schedules.
template<int N,int T,bool Inverse>
DEVICE void transform(F *x, const F *tw, int size) {
    int q=Inverse ? 1 : size/4;
    for(;Inverse ? q<=size/4 : q>0;q=Inverse ? q*4 : q/4) {
        #pragma unroll
        for(int lane=threadIdx.x%T;lane<N/4;lane+=T) {
            int j=lane&(q-1), i=4*(lane-j)+j;
            F a=x[i], b=x[i+q], c=x[i+2*q], d=x[i+3*q];
            F w=tw[q+j], u=tw[2*q+j], v=tw[3*q+j];
            if constexpr(Inverse) {
                butterfly<true>(a,b,w);
                butterfly<true>(c,d,w);
                butterfly<true>(a,c,u);
                butterfly<true>(b,d,v);
            } else {
                butterfly<false>(a,c,u);
                butterfly<false>(b,d,v);
                butterfly<false>(a,b,w);
                butterfly<false>(c,d,w);
            }
            x[i]=a; x[i+q]=b; x[i+2*q]=c; x[i+3*q]=d;
        }
        sync_team<T>();
    }
    if(__ffs(size)%2==0) {
        int h=Inverse ? size/2 : 1;
        // Keep the radix-2 tail rolled to fit two D0 CTAs without spills
        // on sm_89 and sm_90 as well as sm_120.
        #pragma unroll 1
        for(int lane=threadIdx.x%T;lane<N/2;lane+=T) {
            int j=lane&(h-1), i=2*lane-j;
            F a=x[i], b=x[i+h];
            butterfly<Inverse>(a,b,tw[h+j]);
            x[i]=a; x[i+h]=b;
        }
        sync_team<T>();
    }
}

template<int N,int T>
DEVICE void halve(F *x, const F *spectra, const F *tw, int h) {
    // Each lane owns both siblings. Save only the parent even value
    // across the two transforms, then subtract the twisted odd products.
    F even[N/(2*T)];
    int lane=threadIdx.x%T;
    #pragma unroll
    for(int k=0;k<N/(2*T);k++) {
        int t=lane+k*T, j=t&(h-1), i=2*t-j, s=4*(t-j)+j;
        even[k]=x[i];
        F odd=x[i+h];
        x[i]=limb_mul(odd,__ldg(spectra+s+3*h));
        x[i+h]=limb_mul(odd,__ldg(spectra+s+h));
    }
    sync_team<T>();
    transform<N,T,true>(x,tw+2*N,h);
    #pragma unroll
    for(int i=lane;i<N;i+=T) x[i]=mul(x[i],tw[2*N+h+(i&(h-1))]);
    sync_team<T>();
    transform<N,T,false>(x,tw,h);
    #pragma unroll
    for(int k=0;k<N/(2*T);k++) {
        int t=lane+k*T, j=t&(h-1), i=2*t-j, s=4*(t-j)+j;
        x[i]=sub(limb_mul(even[k],__ldg(spectra+s+2*h)),x[i]);
        x[i+h]=sub(limb_mul(even[k],__ldg(spectra+s)),x[i+h]);
    }
    sync_team<T>();
}

// Each half warp computes the high half of a different sibling's IDFT32.
// The final DIT stage only needs the difference, never the low half.
DEVICE F unfold(const F *x, const F *cache, const F *itw, int i) {
    int j=i&15, base=i&-32, s=2*base+2*((i^16)&16)+j;
    F a=limb_mul(x[base+j],__ldg(cache+s)), b=limb_mul(x[base+16+j],__ldg(cache+s+16));
    #pragma unroll
    for(int h=1;h<16;h*=2) {
        F w=itw[h+(j&(h-1))];
        if(j&h) { a=mul(a,w); b=mul(b,w); }
        F u=__shfl_xor_sync(~0u,a,h), v=__shfl_xor_sync(~0u,b,h);
        a=(j&h) ? sub(u,a) : add(a,u);
        b=(j&h) ? sub(v,b) : add(b,v);
    }
    return sub(a,mul(b,itw[16+j]));
}

template<int H>
DEVICE F direct_level(F x,const F *nodes,int i) {
    int j=i&(H-1), base=(i&31)&-int(2*H);
    F v=__shfl_sync(~0u,x,base+j);
    #pragma unroll
    for(int k=0;k<H;k++) {
        F q=__shfl_sync(~0u,x,base+j+H-k);
        v=add(v,mul(q,nodes[(i^H)-j+k]));
    }
    return v;
}

// Packed plan: points, monic coefficients (2,4,8), scaled spectra in
// ascending level order starting at 16, then the mirrored 2N root.
template<int N,int L,int T>
DEVICE void mpe(const F *plans,const F *revs,const F *tw,F *out,F *x) {
    int lane=threadIdx.x%T, teams=blockDim.x/T;
    int poly=blockIdx.x*teams+threadIdx.x/T, block=blockIdx.y;
    const F *points=plans+block*(4+2*(L-4)+2)*N;
    const F *cache=points+4*N, *root=cache+2*N*(L-4);
    const F *rev=revs+2*N*poly;
    for(int i=lane;i<N;i+=T) x[i]=limb_mul(__ldg(root+N+i),rev[N+i]);
    sync_team<T>();
    transform<N,T,true>(x,tw+2*N,N);
    // Reverse and twist in disjoint pairs before adding the mirrored even half.
    for(int i=lane;i<N/2;i+=T) {
        int j=N-1-i;
        F a=x[i], b=x[j];
        x[i]=mul(b,tw[3*N+j]);
        x[j]=mul(a,tw[3*N+i]);
    }
    sync_team<T>();
    transform<N,T,false>(x,tw,N);
    for(int i=lane;i<N;i+=T) x[i]=add(x[i],limb_mul(__ldg(root+i),rev[i]));
    sync_team<T>();
    #pragma unroll 1
    for(int c=L-1;c>4;c--)
        halve<N,T>(x,cache+2*N*(c-4),tw,1<<c);

    out+=(block*gridDim.x*teams+poly)*N;
    #pragma unroll 1
    for(int i=lane;i<N;i+=T) {
        F v=unfold(x,cache,tw+2*N,i);
        v=direct_level<8>(v,points+3*N,i);
        v=direct_level<4>(v,points+2*N,i);
        v=direct_level<2>(v,points+N,i);
        F a=__shfl_sync(~0u,v,i&30), b=__shfl_sync(~0u,v,(i&31)|1);
        out[i]=sub(a,mul(points[i^1],b));
    }
}
extern "C" __global__ void __launch_bounds__(512,2)
tree4096(const F *plans,const F *rev,const F *tw,F *out) {
    __shared__ F tile[4096];
    mpe<4096,12,512>(plans,rev,tw,out,tile);
}
extern "C" __global__ void tree128(const F *plans,const F *rev,const F *tw,F *out) {
    __shared__ F tiles[4][128];
    mpe<128,7,32>(plans,rev,tw,out,tiles[threadIdx.x/32]);
}
extern "C" __global__ void horner128(const F *plans,const F *polys,F *out) {
    // One warp per polynomial, four independent dependency chains per lane.
    int lane=threadIdx.x%32, poly=threadIdx.x/32+blockIdx.x*4;
    const F *points=plans+blockIdx.y*12*128;
    F x[4], v[4]={};
    #pragma unroll
    for(int k=0;k<4;k++) x[k]=points[lane+32*k];
    #pragma unroll 4
    for(int j=127;j>=0;j--) {
        F a=polys[poly*128+j];
        #pragma unroll
        for(int k=0;k<4;k++) v[k]=add(mul(v[k],x[k]),a);
    }
    #pragma unroll
    for(int k=0;k<4;k++) out[(blockIdx.y*gridDim.x*4+poly)*128+lane+32*k]=v[k];
}
