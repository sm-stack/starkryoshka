#include "gl64.cuh"

__constant__ F rc[24]={
    0x1,0x8082,0x800000000000808a,0x8000000080008000,
    0x808b,0x80000001,0x8000000080008081,0x8000000000008009,
    0x8a,0x88,0x80008009,0x8000000a,
    0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
    0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,
    0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008
};
DEVICE F bswap(F x) {
    return F(__byte_perm(unsigned(x),0,0x0123))<<32 | __byte_perm(unsigned(x>>32),0,0x0123);
}
DEVICE unsigned chi32(unsigned x,unsigned y,unsigned z) {
    unsigned r;
    // 0xf0 ^ (~0xcc & 0xaa)
    asm("lop3.b32 %0,%1,%2,%3,0xd2;" : "=r"(r) : "r"(x),"r"(y),"r"(z));
    return r;
}
DEVICE F chi(F x,F y,F z) {
    return F(chi32(x>>32,y>>32,z>>32))<<32 | chi32(x,y,z);
}
template<int K> DEVICE F rot(F x) {
    unsigned a=x,b=x>>32,lo,hi;
    if constexpr(K>=32) { a=x>>32; b=x; }
    asm("shf.l.wrap.b32 %0,%1,%2,%3;" : "=r"(lo) : "r"(b),"r"(a),"n"(K%32));
    asm("shf.l.wrap.b32 %0,%1,%2,%3;" : "=r"(hi) : "r"(a),"r"(b),"n"(K%32));
    return F(hi)<<32 | lo;
}
DEVICE void keccak(F *a) {
    #pragma unroll 1
    for(int round=0;round<24;round++) {
        F c[5],d[5],b[25];
        #pragma unroll
        for(int x=0;x<5;x++) c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        #pragma unroll
        for(int x=0;x<5;x++) d[x]=c[(x+4)%5]^rot<1>(c[(x+1)%5]);
        // Rho and pi. Constant indices let the compiler scalarize all lanes.
#define R(i,k) b[(i)/5+5*((2*((i)%5)+3*((i)/5))%5)]=rot<k>(a[i]^d[(i)%5])
        R(0,0); R(1,1); R(2,62); R(3,28); R(4,27);
        R(5,36); R(6,44); R(7,6); R(8,55); R(9,20);
        R(10,3); R(11,10); R(12,43); R(13,25); R(14,39);
        R(15,41); R(16,45); R(17,15); R(18,21); R(19,8);
        R(20,18); R(21,2); R(22,61); R(23,56); R(24,14);
#undef R
        #pragma unroll
        for(int y=0;y<25;y+=5) {
            #pragma unroll
            for(int x=0;x<5;x++) a[y+x]=chi(b[y+x],b[y+(x+1)%5],b[y+(x+2)%5]);
        }
        a[0]^=rc[round];
    }
}
extern "C" __global__ void keccak_f(const F *in, F *out) {
    F a[25];
    #pragma unroll
    for(int i=0;i<25;i++) a[i]=in[tid()*25+i];
    keccak(a);
    #pragma unroll
    for(int i=0;i<25;i++) out[tid()*25+i]=a[i];
}

// Absorb a big-endian field payload starting at byte 26. The rate is 17
// little-endian lanes. Carry two payload bytes across each rate boundary.
template<int Words, int Stride=1> DEVICE void leaf04(const F *payload, F *out, F first) {
    F idx=bswap(first+tid());
    F a[25]={0x300000004ULL,0x80000000001ULL|(F(Words==96)<<8)|(idx<<48),
             idx>>16,Words/32};
    // MPE tiles store a block of Stride points per polynomial.
    payload+=(tid()/Stride)*Words*Stride+tid()%Stride;
    constexpr int blocks=(26+8*Words)/136+1;
    F tail=0;
    #pragma unroll
    for(int k=0;k<blocks;k++) {
        #pragma unroll
        for(int j=0;j<17;j++) {
            int i=k*17+j-3;
            if(i>=0 && i<=Words) {
                F x=i<Words?bswap(payload[i*Stride]):1;
                a[j]^=tail|(x<<16);
                tail=x>>48;
            }
        }
        if(k==blocks-1) a[16]^=1ULL<<63;
        keccak(a);
    }
    #pragma unroll
    for(int i=0;i<4;i++) out[4*tid()+i]=a[i];
}
extern "C" __global__ void leaf3(const F *in,F *out,F first) { leaf04<32>(in,out,first); }
extern "C" __global__ void leaf6(const F *in,F *out,F first) { leaf04<96>(in,out,first); }

extern "C" __global__ void indexed_d0(const F *in,F *out,F first) { leaf04<32,4096>(in,out,first); }
extern "C" __global__ void indexed_d1(const F *in,F *out,F first) { leaf04<96,128>(in,out,first); }

// The two raw digests start at offsets 22 and 58, with BE32 lengths.
extern "C" __global__ void node05(const F *in,F *out,unsigned tree,unsigned depth) {
    F d=bswap(depth)>>32;
    F a[25]={0x400000005ULL,0x40000000001ULL|(F(tree)<<8)|(d<<48),
             0x200000000000ULL|(d>>16)};
    a[7]=0x2000; a[11]=0x10000; a[16]=1ULL<<63;
    #pragma unroll
    for(int i=0;i<4;i++) {
        F l=in[8*tid()+i], r=in[8*tid()+4+i];
        a[2+i]|=l<<48; a[3+i]|=l>>16;
        a[7+i]|=r<<16; a[8+i]|=r>>48;
    }
    keccak(a);
    #pragma unroll
    for(int i=0;i<4;i++) out[4*tid()+i]=a[i];
}

// The immutable padded 06 frame has an eight-byte hole at byte 53.
extern "C" __global__ void grind_keccak(const F *frame,F *best,F start,unsigned bits) {
    F a[25]={};
    #pragma unroll
    for(int i=0;i<17;i++) a[i]=frame[i];
    F n=start+tid(), w=bswap(n);
    a[6]|=w<<40; a[7]|=w>>24;
    keccak(a);
    unsigned zeros=0;
    #pragma unroll
    for(int i=0;i<4;i++) if(zeros==64*i) zeros+=__clzll(bswap(a[i]));
    submit_min(zeros>=bits?n:~0ULL,best);
}
