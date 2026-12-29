#include "gl64.cuh"

// One CTA per (point block, polynomial). Each shared buffer holds N values.
// At each step the CTA processes *all* sibling pairs at that depth. No
// intermediate remainders cross the global-memory boundary.
template<int N, bool Inverse>
DEVICE void transform(F *x, const F *tw, int size) {
    for(int h=Inverse?1:size/2; Inverse ? h<size : h>0; h=Inverse?h*2:h/2) {
        for(int i=threadIdx.x;i<N/2;i+=blockDim.x) {
            int j=i&(h-1), k=2*i-j;
            F a=x[k], b=x[k+h], w=tw[h+j];
            if constexpr(Inverse) b=mul(b,w);
            x[k]=add(a,b);
            x[k+h]=Inverse ? sub(a,b) : mul(sub(a,b),w);
        }
        __syncthreads();
    }
}
template<int N>
DEVICE void halve(const F *cur, F *next, const F *spectra, const F *tw, int h) {
    // DFT(child) = scaled even product - DFT(twist * IDFT(odd product)).
    for(int i=threadIdx.x;i<N;i+=blockDim.x) {
        int j=i&(h-1), base=i&-int(2*h);
        next[i]=mul(cur[base+h+j],spectra[2*((i^h)-j)+h+j]);
    }
    __syncthreads();
    transform<N,true>(next,tw+2*N,h);
    for(int i=threadIdx.x;i<N;i+=blockDim.x)
        next[i]=mul(next[i],tw[2*N+h+(i&(h-1))]);
    __syncthreads();
    transform<N,false>(next,tw,h);
    for(int i=threadIdx.x;i<N;i+=blockDim.x) {
        int j=i&(h-1), base=i&-int(2*h);
        next[i]=sub(mul(cur[base+j],spectra[2*((i^h)-j)+j]),next[i]);
    }
    __syncthreads();
}
template<int N,int T>
DEVICE void unfold(F *cur,F *scratch,const F *cache,const F *itw) {
    // Each size-32 parent needs both full inverse transforms. Keep the
    // first high half in registers while using scratch for its sibling.
    F left[N/(2*T)];
    #pragma unroll
    for(int side=0;side<2;side++) {
        for(int i=threadIdx.x;i<N;i+=T)
            scratch[i]=mul(cur[i],cache[2*(i&-32)+(1-side)*32+(i&31)]);
        __syncthreads();
        transform<N,true>(scratch,itw,32);
        #pragma unroll
        for(int k=0;k<N/(2*T);k++) {
            int i=threadIdx.x+k*T, j=2*i-(i&15);
            if(!side) left[k]=scratch[j+16];
            else { cur[j]=left[k]; cur[j+16]=scratch[j+16]; }
        }
        __syncthreads();
    }
}
template<int N,int H>
DEVICE void direct_level(const F *cur,F *next,const F *nodes) {
    for(int i=threadIdx.x;i<N;i+=blockDim.x) {
        int j=i&(H-1), base=i&-int(2*H);
        F v=cur[base+j];
        #pragma unroll
        for(int k=0;k<H;k++)
            v=add(v,mul(cur[base+j+H-k],nodes[(i^H)-j+k]));
        next[i]=v;
    }
    __syncthreads();
}

// Packed plan: points, monic coefficients (2,4,8), scaled spectra in
// ascending level order starting at 16, then the mirrored 2N root.
template<int N,int L,int T>
DEVICE void mpe(const F *plans,const F *revs,const F *tw,F *out,F *shared) {
    int poly=blockIdx.x, block=blockIdx.y;
    const F *points=plans+block*(4+2*(L-4)+2)*N;
    const F *cache=points+4*N, *root=cache+2*N*(L-4);
    const F *rev=revs+2*N*poly;
    F *cur=shared, *tmp=shared+N;
    // Top: reverse the twisted odd half before adding the mirrored even half.
    for(int i=threadIdx.x;i<N;i+=T) tmp[i]=mul(root[N+i],rev[N+i]);
    __syncthreads();
    transform<N,true>(tmp,tw+2*N,N);
    for(int i=threadIdx.x;i<N;i+=T) cur[N-1-i]=mul(tmp[i],tw[3*N+i]);
    __syncthreads();
    transform<N,false>(cur,tw,N);
    for(int i=threadIdx.x;i<N;i+=T) cur[i]=add(cur[i],mul(root[i],rev[i]));
    __syncthreads();
    for(int c=L-1;c>4;c--) {
        halve<N>(cur,tmp,cache+2*N*(c-4),tw,1<<c);
        F *old=cur; cur=tmp; tmp=old;
    }
    unfold<N,T>(cur,tmp,cache,tw+2*N);
    direct_level<N,8>(cur,tmp,points+3*N);
    direct_level<N,4>(tmp,cur,points+2*N);
    direct_level<N,2>(cur,tmp,points+N);
    out+=(block*gridDim.x+poly)*N;
    for(int i=threadIdx.x;i<N;i+=T)
        out[i]=sub(tmp[i&-2],mul(points[i^1],tmp[i|1]));
}
extern "C" __global__ void tree4096(const F *plans,const F *rev,const F *tw,F *out) {
    extern __shared__ F tiles[];
    mpe<4096,12,256>(plans,rev,tw,out,tiles);
}
extern "C" __global__ void tree128(const F *plans,const F *rev,const F *tw,F *out) {
    __shared__ F tiles[256];
    mpe<128,7,64>(plans,rev,tw,out,tiles);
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
