#include "gl64.cuh"

// Column-major Ef openings. Pair consecutive rows, least significant bit
// first, exactly as in proof::prover::round_values and late::sample_block.
extern "C" __global__ void zero_fold(const Ef *src, Ef *dst, const Ef *coin, unsigned cells) {
    unsigned i=tid();
    if(i>=cells) return;
    Ef a=src[2*i], b=src[2*i+1];
    dst[i]=add(a,mul(*coin,sub(b,a)));
}

DEVICE Ef restrict_pair(const Ef *p, unsigned t) {
    Ef a=p[0], d=sub(p[1],a);
    return add(a,Ef{mul(d.a,t),mul(d.b,t),mul(d.c,t)});
}

DEVICE Ef warp_sum(Ef v) {
    #pragma unroll
    for(int delta=16;delta;delta/=2) {
        Ef w={__shfl_down_sync(~0u,v.a,delta),__shfl_down_sync(~0u,v.b,delta),
              __shfl_down_sync(~0u,v.c,delta)};
        v=add(v,w);
    }
    return v;
}

// Both reductions use exactly 256 threads, with zero contributions for
// inactive rows. No warp exits early, even in the last bridge round.
DEVICE void block_sum(Ef v, Ef *out) {
    __shared__ Ef partial[8];
    unsigned lane=threadIdx.x&31, warp=threadIdx.x>>5;
    v=warp_sum(v);
    if(!lane) partial[warp]=v;
    __syncthreads();
    if(!warp) {
        v=warp_sum(lane<8 ? partial[lane] : Ef{});
        if(!lane) *out=v;
    }
}

// Shared degree-eight part of Chips::third and permutation_rows.
// F6 -> F7 -> OUT. Move the external linear layer onto the batching
// weights once on the host. Each sample owns a separate grid row.
extern "C" __global__ void zero_samples(const Ef *src, const Ef *eq, const Ef *batch,
                                       const F *keys, Ef *partial, unsigned pairs,
                                       unsigned main_col, unsigned flag_col) {
    unsigned t=blockIdx.y, rows=2*pairs;
    Ef sum={};
    if(tid()<pairs) {
        const Ef *pair=src+2*tid();
        const Ef *main=pair+main_col*rows;
        #pragma unroll 1
        for(int r=0;r<2;r++) {
            Ef acc={};
            #pragma unroll 1
            for(int j=0;j<16;j++) {
                Ef x=restrict_pair(main+((r ? 20 : 0)+j)*rows,t);
                Ef y=restrict_pair(main+((r ? 36 : 20)+j)*rows,t);
                x.a=add(x.a,keys[118+16*r+j]);
                Ef x2=mul(x,x), x3=mul(x2,x);
                Ef z=mul(mul(x3,x3),x);
                acc=add(acc,sub(mul(batch[j],y),mul(batch[16+j],z)));
            }
            sum=r ? add(sum,mul(batch[32],acc)) : acc;
        }
        Ef flag=restrict_pair(pair+flag_col*rows,t);
        sum=mul(eq[tid()],mul(flag,sum));
    }
    block_sum(sum,partial+t*gridDim.x+blockIdx.x);
}

extern "C" __global__ void zero_reduce(const Ef *partial, Ef *samples, unsigned blocks) {
    Ef acc={};
    for(unsigned i=threadIdx.x;i<blocks;i+=blockDim.x)
        acc=add(acc,partial[blockIdx.y*blocks+i]);
    block_sum(acc,samples+blockIdx.y);
}
