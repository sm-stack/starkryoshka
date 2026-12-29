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
    return s < a ? s + EPS : canonical(s);
}
DEVICE F sub(F a, F b) { return a - b - (a < b ? EPS : 0); }
DEVICE F reduce128(F lo, F hi) {
    // 2^64 = EPS and 2^96 = -1.
    F a = sub(lo, hi >> 32);
    F b = (hi & EPS) * EPS;
    F s = a + b;
    return canonical(s + (s < a ? EPS : 0));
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
    F ab=sub(mul(add(x.a,x.b),add(y.a,y.b)),add(a,b));
    F ac=sub(mul(add(x.a,x.c),add(y.a,y.c)),add(a,c));
    F bc=sub(mul(add(x.b,x.c),add(y.b,y.c)),add(b,c));
    // u^3 = 1 + u, u^4 = u + u^2.
    return {add(a,bc), add(ab,add(bc,c)), add(ac,add(b,c))};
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
