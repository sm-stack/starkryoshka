// Run the real scaling and radix-16 kernels as C++, one thread per lane of
// a warp, and compare the codeword with the Rust transform. Only the field
// product's PTX is replaced.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using std::min;
struct ulonglong2 { unsigned long long x,y; };
struct Index { unsigned x,y; };
static thread_local Index threadIdx{},blockIdx{};
static Index blockDim{32,1},gridDim{};
#define __device__
#define __global__
#define __forceinline__ inline
#define __shared__ static
#define __align__(n) __attribute__((aligned(n)))
#define __maxnreg__(n)
#define __syncthreads() warp_sync()
#define __syncwarp() warp_sync()
#define __shfl_down_sync(mask,val,d) val
#define __shfl_xor_sync(mask,val,d) exchange(val,d)
#define atomicMin(p,x) (*(p)=min(*(p),x))
#define __umul64hi(x,y) ((unsigned long long)((__uint128_t)(x)*(y)>>64))
#define asm(...) return mul(a,b)

static std::atomic<unsigned> arrived{0},phase{0};
static void warp_sync() {
    unsigned now=phase.load();
    if(arrived.fetch_add(1)+1==32) { arrived=0; phase.fetch_add(1); }
    else while(phase.load()==now) std::this_thread::yield();
}
static unsigned long long exchange(unsigned long long v,unsigned d) {
    static unsigned long long slots[32];
    slots[threadIdx.x]=v;
    warp_sync();
    v=slots[threadIdx.x^d];
    warp_sync();
    return v;
}
static unsigned __brev(unsigned x) {
    unsigned y=0;
    for(int i=0;i<32;i++) y|=((x>>i)&1)<<(31-i);
    return y;
}
#include "poseidon2.cuh"
#include "ntt.cu"
#include "zerocheck.cu"
#include "prove.cu"

template<class T> void read(T *v,size_t n) { size_t got=fread(v,sizeof(T),n,stdin); assert(got==n); (void)got; }
template<class K> void launch(unsigned lanes,K kernel) {
    assert(lanes%32==0);
    std::vector<std::thread> warp;
    for(unsigned lane=0;lane<32;lane++) warp.emplace_back([=] {
        threadIdx.x=lane;
        for(blockIdx.x=0;blockIdx.x<lanes/32;blockIdx.x++) { kernel(); warp_sync(); }
    });
    for(auto &t:warp) t.join();
}

int main() {
    unsigned a,b,degree,lead,np;
    read(&a,1); read(&b,1); read(&degree,1); read(&lead,1); read(&np,1);
    unsigned n=1u<<a,total=degree<<b;
    std::vector<F> in(size_t(degree)*n),powers(np),tw(n),want(total),code(total,~0ULL);
    read(in.data(),in.size()); read(powers.data(),np); read(tw.data(),n); read(want.data(),total);
    using Kernel=void(const F *,const F *,const F *,F *,unsigned,unsigned);
    Kernel *kernels[]={scale_cosets,scale_dif2,scale_dif4,scale_dif8,scale_dif16};
    F *out=code.data();
    const F *src=in.data(),*p=powers.data(),*w=tw.data();
    launch(total>>min(lead,3u),[=]{ kernels[lead](src,p,w,out,a,b); });
    unsigned size=n>>lead;
    for(;size>1024;size/=16) launch(total/8,[=]{ dif_global(out,w,size/16); });
    assert(size==1024);
    // Plain radix-2 stages stand in for the unchanged shared-memory tile.
    for(unsigned half=512;half;half/=2)
        for(unsigned i=0;i<total;i++) if(!(i&half)) {
            F x=code[i],y=code[i+half];
            code[i]=add(x,y); code[i+half]=mul(sub(x,y),tw[half+(i&(half-1))]);
        }
    for(unsigned i=0;i<total;i++) {
        unsigned limb=i>>b,natural=i&((1u<<b)-1);
        F got=code[position(natural,a,b)+(limb<<b)];
        if(got!=want[i]) {
            fprintf(stderr,"a=%u b=%u lead=%u limb=%u index=%u: %llu vs %llu\n",a,b,lead,limb,natural,got,want[i]);
            return 1;
        }
    }
}
