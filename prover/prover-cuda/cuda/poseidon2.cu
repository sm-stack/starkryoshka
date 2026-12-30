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

// Every parent starts at a 128-byte boundary in the level arena.
template<bool Tail>
DEVICE void parent(const F *in,const F *keys,F *out) {
    F s[16];
    #pragma unroll
    for(int i=0;i<8;i++) {
        ulonglong2 v=reinterpret_cast<const ulonglong2 *>(in)[i];
        s[2*i]=v.x; s[2*i+1]=v.y;
    }
    if constexpr(!Tail) {
        compress(s,NODE,keys,out);
        return;
    }
    s[15]=add(s[15],NODE);
    poseidon(s,keys);
    // Reread the feed-forward input instead of carrying four extra
    // field elements across the permutation in the serial tree tail.
    #pragma unroll
    for(int j=0;j<4;j++) out[j]=add(s[j],static_cast<const volatile F *>(in)[j]);
}
extern "C" __global__ void parent16(F *arena,const F *keys,unsigned count,unsigned src,unsigned dst) {
    if(tid()<count) parent<false>(arena+src+tid()*16,keys,arena+dst+4*tid());
}

// The final three levels fit in one warp. Each level is disjoint and
// remains available for authentication paths.
extern "C" __global__ void __maxnreg__(64)
tree_top(F *arena,const F *keys,unsigned src) {
    #pragma unroll 1
    for(unsigned count=64;count>1;count/=4) {
        unsigned dst=src+4*count;
        if(threadIdx.x<count/4)
            parent<true>(arena+src+threadIdx.x*16,keys,arena+dst+4*threadIdx.x);
        __syncwarp();
        src=dst;
    }
}

// BEEP uses the rate-12 overwrite sponge, not the WHIR LEAF16 compressor.
// Each pair of lanes reads two adjacent points from two polynomials,
// then exchanges the off-diagonal words. N and both row widths are even.
template<int N,int Rows>
DEVICE void beep_leaf(const F *values,const F *keys,F *out) {
    unsigned odd=tid()&1;
    const F *p=values+(tid()/N)*Rows*N+(tid()%N-odd);
    F s[16]={}, head[4];
    s[12]=0x4c45414600000001ULL;
    #pragma unroll 1
    for(int row=0;row<Rows;row+=12) {
        #pragma unroll
        for(int j=0;j<12;j+=2) {
            ulonglong2 v={};
            if(row+j<Rows)
                v=*reinterpret_cast<const ulonglong2 *>(p+(row+j+odd)*N);
            F other=__shfl_xor_sync(~0u,odd ? v.x : v.y,1);
            s[j]=odd ? other : v.x;
            s[j+1]=odd ? v.y : other;
        }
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
