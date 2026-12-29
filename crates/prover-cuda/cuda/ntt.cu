#include "poseidon2.cuh"

// R inputs spaced stride apart, with the same low index j. Fuse log2(R)
// DIF stages in registers. Each stage reuses its twiddles across subgroups.
template<int R>
DEVICE void dif(F (&x)[R], const F *tw, unsigned stride, unsigned j) {
    #pragma unroll
    for(int h=R/2;h;h/=2) {
        #pragma unroll
        for(int k=0;k<h;k++) {
            F w=tw[(h+k)*stride+j];
            #pragma unroll
            for(int i=k;i<R;i+=2*h) {
                F a=x[i], b=x[i+h];
                x[i]=add(a,b);
                x[i+h]=mul(sub(a,b),w);
            }
        }
    }
}

// Load each coefficient once for all 64 cosets. Warp r handles c=r+8t.
// With z=(7*w^r)^n, (7*w^c)^n = z * omega8^t. Fold k and k+8
// together, then an 8-point DIF gives all eight evaluations for this warp.
extern "C" __global__ void cosets(const F *coeff, const F *powers, const F *tw,
                                  F *dst, unsigned n) {
    __shared__ F tile[16][32];
    unsigned lane=threadIdx.x&31, r=threadIdx.x>>5, i=32*blockIdx.x+lane;
    tile[r][lane]=coeff[i+r*n];
    tile[r+8][lane]=coeff[i+(r+8)*n];
    __syncthreads();
    unsigned pitch=2048+n/2048;
    const F *z=powers+64*pitch+9*r;
    F x[8];
    #pragma unroll
    for(int k=0;k<8;k++) {
        F v=add(tile[k][lane],mul(tile[k+8][lane],z[8]));
        x[k]=k ? mul(v,z[k]) : v;
    }
    dif(x,tw,1,0);
    #pragma unroll
    for(unsigned k=0;k<8;k++) {
        unsigned c=r+8*(__brev(k)>>29);
        const F *p=powers+c*pitch;
        dst[c*n+i]=mul(x[k],mul(p[i&2047],p[2048+(i>>11)]));
    }
}

extern "C" __global__ void dif_global(F *x, const F *tw, unsigned stride) {
    unsigned j=tid()&(stride-1);
    x+=16*(tid()-j)+j;
    F v[16];
    #pragma unroll
    for(int k=0;k<16;k++) v[k]=x[k*stride];
    dif(v,tw,stride,j);
    #pragma unroll
    for(int k=0;k<16;k++) x[k*stride]=v[k];
}

// Each tile finishes ten stages. In commitment mode one thread owns an
// entire leaf, so the last codeword store and gather never leave the CTA.
template<int T>
DEVICE void finish_tile(const F *x, const F *tw, F *tile) {
    #pragma unroll
    for(int k=0;k<1024;k+=T) {
        int i=k+threadIdx.x;
        tile[i]=x[i];
    }
    #pragma unroll
    for(unsigned q=256;q;q>>=2) {
        __syncthreads();
        #pragma unroll
        for(unsigned lane=threadIdx.x;lane<256;lane+=T) {
            unsigned j=lane&(q-1), start=4*(lane-j)+j;
            F v[4];
            #pragma unroll
            for(int k=0;k<4;k++) v[k]=tile[start+k*q];
            dif(v,tw,q,j);
            #pragma unroll
            for(int k=0;k<4;k++) tile[start+k*q]=v[k];
        }
    }
    __syncthreads();
}
extern "C" __global__ void dif_tile(F *x, const F *tw) {
    __shared__ F tile[1024];
    x+=1024*blockIdx.x;
    finish_tile<256>(x,tw,tile);
    #pragma unroll
    for(int j=0;j<1024;j+=256) x[threadIdx.x+j]=tile[threadIdx.x+j];
}

extern "C" __global__ void gather16(const F *x, const F *tw, const F *keys,
                                   F *leaves, unsigned log_n, unsigned finish) {
    __shared__ F tile[1024];
    x+=1024*blockIdx.x;
    // The untimed standalone LDE check hashes a fully materialized tile.
    if(finish) finish_tile<64>(x,tw,tile);
    unsigned coset=tid()>>(log_n-4), row=__brev(tid())>>(32-log_n+4);
    F s[16];
    #pragma unroll
    for(unsigned j=0;j<16;j++) {
        unsigned i=16*threadIdx.x+(__brev(j)>>28);
        s[j]=finish ? tile[i] : x[i];
    }
    compress(s,LEAF16,keys,leaves+4*(64*row+coset));
}
