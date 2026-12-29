#include "poseidon2.cu"
#include "ntt.cu"
#include "keccak.cu"
#include "beep_mpe.cu"
#include "zerocheck.cu"
#include "rows.cu"
#include "guest.cu"
#include "prove.cu"

extern "C" __global__ void empty() {}

// Use a 64-bit grid stride and a nonconstant pattern even beyond 16 GiB.
extern "C" __global__ void touch(F *arena, F words) {
    for(F i=tid();i<words;i+=gridDim.x*blockDim.x) arena[i]=i^P;
}
extern "C" __global__ void check_touch(const F *arena, F words, F *bad) {
    for(F i=tid();i<words;i+=gridDim.x*blockDim.x)
        if(arena[i]!=(i^P)) atomicMin(bad,i);
}

template<bool Limb> DEVICE void chain(const F *in, F *out, unsigned reps) {
    F a=in[tid()*2], b=in[tid()*2+1], x=a;
    for(unsigned i=0;i<reps;i++) x=Limb ? limb_mul(x,b) : mul(x,b);
    out[tid()*3]=x; out[tid()*3+1]=add(a,b); out[tid()*3+2]=sub(a,b);
}
extern "C" __global__ void mul64(const F *in,F *out,unsigned reps) {
    chain<false>(in,out,reps);
}
extern "C" __global__ void mul32(const F *in,F *out,unsigned reps) {
    chain<true>(in,out,reps);
}
extern "C" __global__ void cubic(const Ef *in,Ef *out,unsigned reps) {
    Ef a=in[tid()*2], b=in[tid()*2+1], x=a;
    for(unsigned i=0;i<reps;i++) x=mul(x,b);
    out[tid()*3]=x; out[tid()*3+1]=add(a,b); out[tid()*3+2]=sub(a,b);
}
#include "lookup.cu"
