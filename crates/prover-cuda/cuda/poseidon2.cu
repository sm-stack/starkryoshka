#include "poseidon2.cuh"

extern "C" __global__ void permute16(const F *input, const F *keys, F *output) {
    F s[16];
    #pragma unroll
    for(int i=0;i<16;i++) s[i]=input[tid()*16+i];
    poseidon(s,keys);
    #pragma unroll
    for(int i=0;i<16;i++) output[tid()*16+i]=s[i];
}

extern "C" __global__ void hash16(const F *input, const F *keys, F *out,
                                 unsigned count, unsigned src, unsigned dst, F tag) {
    if(tid()>=count) return;
    F s[16];
    #pragma unroll
    for(int i=0;i<16;i++) s[i]=input[src+tid()*16+i];
    compress(s,tag,keys,out+dst+4*tid());
}

extern "C" __global__ void grind_stage_a(const F *capacity, const F *keys, F *best,
                                        F start, unsigned bits) {
    F n=start+tid(), s[16]={canonical(n)};
    #pragma unroll
    for(int i=0;i<4;i++) s[12+i]=capacity[i];
    poseidon(s,keys);
    submit_min((s[0] & ((1ULL<<bits)-1)) ? ~0ULL : n,best);
}

extern "C" __global__ void parent16(F *arena,const F *keys,unsigned count,unsigned src,unsigned dst) {
    if(tid()>=count) return;
    F s[16];
    #pragma unroll
    for(int i=0;i<16;i++) s[i]=arena[src+tid()*16+i];
    compress(s,NODE,keys,arena+dst+4*tid());
}

// Up to 4096 children. Keep disjoint levels in the arena so the entire
// authentication tree survives. The CTA barrier also orders global stores.
extern "C" __global__ void __maxnreg__(96)
tree_top(F *arena,const F *keys,unsigned count,unsigned src) {
    while(count>1) {
        unsigned dst=src+4*count;
        count/=4;
        for(unsigned t=threadIdx.x;t<count;t+=blockDim.x) {
            F s[16];
            #pragma unroll
            for(int i=0;i<16;i++) s[i]=arena[src+t*16+i];
            compress(s,NODE,keys,arena+dst+4*t);
        }
        __syncthreads();
        src=dst;
    }
}

// BEEP uses the rate-12 overwrite sponge, not the WHIR LEAF16 compressor.
// Consecutive threads read consecutive points of the same polynomial.
template<int N,int Rows>
DEVICE void beep_leaf(const F *values,const F *keys,F *out) {
    const F *p=values+(tid()/N)*Rows*N+tid()%N;
    F s[16]={}, head[4];
    s[12]=0x4c45414600000001ULL;
    #pragma unroll 1
    for(int row=0;row<Rows;row+=12) {
        #pragma unroll
        for(int j=0;j<12;j++) s[j]=row+j<Rows ? p[(row+j)*N] : 0;
        #pragma unroll
        for(int j=0;j<4;j++) head[j]=s[j];
        poseidon(s,keys);
    }
    #pragma unroll
    for(int j=0;j<4;j++) out[4*tid()+j]=add(s[j],head[j]);
}
extern "C" __global__ void beep_d0(const F *values,const F *keys,F *out) {
    beep_leaf<4096,128>(values,keys,out);
}
extern "C" __global__ void beep_d1(const F *values,const F *keys,F *out) {
    beep_leaf<128,96>(values,keys,out);
}
