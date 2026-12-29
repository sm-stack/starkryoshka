#include "poseidon2.cuh"

extern "C" __global__ void permute16(const F *input, const F *keys, F *output) {
    F s[16];
    #pragma unroll
    for(int i=0;i<16;i++) s[i]=input[tid()*16+i];
    poseidon(s,keys);
    #pragma unroll
    for(int i=0;i<16;i++) output[tid()*16+i]=s[i];
}

// Levels are disjoint slices of a single arena. The host launches one
// grid per level, down to a single parent.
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
