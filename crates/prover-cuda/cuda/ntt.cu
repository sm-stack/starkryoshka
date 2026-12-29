#include "poseidon2.cuh"

// One thread per reduced coefficient per coset. Factor shift^i into
// powers of shift and shift^2048 to keep the public table small.
extern "C" __global__ void cosets(const F *coeff, const F *powers, F *dst, unsigned n) {
    unsigned i=tid()&(n-1), c=tid()/n;
    const F *p=powers+c*(2049+n/2048);
    F a=coeff[i+15*n];
    #pragma unroll
    for(int k=14;k>=0;k--) a=add(coeff[i+k*n],mul(a,p[0]));
    dst[tid()]=mul(a,mul(p[1+(i&2047)],p[2049+(i>>11)]));
}

// Compose two radix-2 DIF stages without a global intermediate. tw[h+j]
// is the j-th power of the primitive 2h-th root (same layout as BEEP).
DEVICE void dif4(F *x, const F *tw, unsigned q, unsigned lane) {
    unsigned j=lane&(q-1);
    x+=4*(lane-j)+j;
    F a=x[0], b=x[q], c=x[2*q], d=x[3*q];
    F u=add(a,c), v=add(b,d);
    F r=mul(sub(a,c),tw[2*q+j]), s=mul(sub(b,d),tw[3*q+j]);
    F w=tw[q+j];
    x[0]=add(u,v); x[q]=mul(sub(u,v),w);
    x[2*q]=add(r,s); x[3*q]=mul(sub(r,s),w);
}
extern "C" __global__ void dif_global(F *x, const F *tw, unsigned quarter) {
    dif4(x,tw,quarter,tid());
}
extern "C" __global__ void dif_tile(F *x, const F *tw) {
    __shared__ F tile[1024];
    unsigned i=threadIdx.x;
    x+=1024*blockIdx.x;
    #pragma unroll
    for(int j=0;j<1024;j+=256) tile[i+j]=x[i+j];
    #pragma unroll
    for(unsigned q=256;q;q>>=2) {
        __syncthreads();
        dif4(tile,tw,q,i);
    }
    __syncthreads();
    #pragma unroll
    for(int j=0;j<1024;j+=256) x[i+j]=tile[i+j];
}
extern "C" __global__ void gather16(const F *x, const F *keys, F *leaves, unsigned log_n) {
    unsigned row=tid()>>6, coset=tid()&63;
    unsigned start=(coset<<log_n)+(__brev(row)>>(32-log_n+4))*16;
    F s[16];
    #pragma unroll
    for(unsigned j=0;j<16;j++) s[j]=x[start+(__brev(j)>>28)];
    compress(s,LEAF16,keys,leaves+tid()*4);
}
