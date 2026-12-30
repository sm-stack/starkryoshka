#pragma once
#include <stdint.h>

using F = unsigned long long;
constexpr F P = 0xffffffff00000001ULL;
constexpr F EPS = 0xffffffffULL;
#define DEVICE __device__ __forceinline__

// All public operands and outputs are canonical. For a+b < 2p a carry
// correction cannot itself overflow. Reduction also accepts a full 128 bits.
DEVICE F canonical(F x) { return x >= P ? x - P : x; }
DEVICE F add(F a, F b) {
    F s = a + b;
    // ptxas 12.8.93 on sm_120 merged separate +EPS and -P corrections
    // under the carry predicate alone, breaking e.g. 1 + (P-1).
    return s + ((s < a || s >= P) ? EPS : 0);
}
DEVICE F sub(F a, F b) { return a - b - (a < b ? EPS : 0); }
DEVICE F reduce128(F lo, F hi) {
    // 2^64 = EPS and 2^96 = -1.
    F a = sub(lo, hi >> 32);
    F b = (hi & EPS) * EPS;
    F s = a + b;
    // Even for noncanonical a, a+b <= (2^64-1) + EPS^2 = 2P-2.
    // One correction suffices. Keep the single add as above.
    return s + ((s < a || s >= P) ? EPS : 0);
}
DEVICE F mul(F a, F b) { return reduce128(a * b, __umul64hi(a,b)); }

DEVICE F limb_mul(F a, F b) {
    F lo, hi;
    // Carry flags are local to one asm statement. Sum shifted cross
    // products separately so the extra bit of their sum is never lost.
    asm("{ .reg .u64 t; .reg .u32 x,y,u,v,l,m,h,k;\n"
        "mov.b64 {x,y},%2; mov.b64 {u,v},%3;\n"
        "mul.wide.u32 t,x,u; mov.b64 {l,m},t;\n"
        "mul.wide.u32 t,y,v; mov.b64 {h,k},t;\n"
        "mul.wide.u32 t,x,v; mov.b64 {x,v},t;\n"
        "add.cc.u32 m,m,x; addc.cc.u32 h,h,v; addc.u32 k,k,0;\n"
        "mul.wide.u32 t,y,u; mov.b64 {y,u},t;\n"
        "add.cc.u32 m,m,y; addc.cc.u32 h,h,u; addc.u32 k,k,0;\n"
        "mov.b64 %0,{l,m}; mov.b64 %1,{h,k}; }"
        : "=l"(lo), "=l"(hi) : "l"(a), "l"(b));
    return reduce128(lo, hi);
}

struct Ef { F a,b,c; };
DEVICE Ef add(Ef x, Ef y) { return {add(x.a,y.a), add(x.b,y.b), add(x.c,y.c)}; }
DEVICE Ef sub(Ef x, Ef y) { return {sub(x.a,y.a), sub(x.b,y.b), sub(x.c,y.c)}; }
DEVICE Ef mul(Ef x, Ef y) {
    F a=mul(x.a,y.a), b=mul(x.b,y.b), c=mul(x.c,y.c);
    // Difference products give ab = a+b - (x.a*y.b + x.b*y.a),
    // and similarly for ac, bc. Share the diagonal sums after folding
    // u^3 = 1+u and u^4 = u+u^2. No wide accumulators or extra products.
    F ab=mul(sub(x.a,x.b),sub(y.a,y.b));
    F ac=mul(sub(x.a,x.c),sub(y.a,y.c));
    F bc=mul(sub(x.b,x.c),sub(y.b,y.c));
    F t=add(b,c), v=add(a,t), lo=sub(v,bc);
    return {lo, add(lo,sub(t,ab)), add(v,sub(c,ac))};
}

DEVICE unsigned tid() { return blockIdx.x * blockDim.x + threadIdx.x; }

// No early exits: every warp participates, including warps with no hit.
DEVICE void submit_min(F value, F *best) {
    __shared__ F minima[32];
    unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    #pragma unroll
    for(int d=16; d; d>>=1) value=min(value,__shfl_down_sync(~0u,value,d));
    if(!lane) minima[warp]=value;
    __syncthreads();
    if(!warp) {
        value = lane < blockDim.x/32 ? minima[lane] : ~0ULL;
        #pragma unroll
        for(int d=16; d; d>>=1) value=min(value,__shfl_down_sync(~0u,value,d));
        if(!lane && value!=~0ULL) atomicMin(best,value);
    }
}
