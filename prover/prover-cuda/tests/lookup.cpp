// Compile the kernel bodies as ordinary C++ for fixture parity without
// a driver. Only the inter-lane scan is replaced by a serial prefix.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
using std::min;
struct ulonglong2 { unsigned long long x,y; };
struct Index { unsigned x,y; } threadIdx{},blockIdx{},blockDim{256,1},gridDim{};
#define __device__
#define __global__
#define __forceinline__ inline
#define __shared__ static
#define __syncthreads()
#define __shfl_down_sync(mask,val,d) val
#define __shfl_up_sync(mask,val,d) val
#define atomicMin(p,x) (*(p)=min(*(p),x))
#define atomicOr(p,x) (*(p)|=(x))
#define __umul64hi(x,y) ((unsigned long long)((__uint128_t)(x)*(y)>>64))
#define asm(...) return mul(a,b)
#include "gl64.cuh"
#include "zerocheck.cu"
#include "rows.cu"
DEVICE Ef scaled(Ef x,F y) {return {mul(x.a,y),mul(x.b,y),mul(x.c,y)};}
#include "lookup.cu"
using namespace lookup;
template<class T> void read(T *v,unsigned n) {assert(fread(v,sizeof(T),n,stdin)==n);}
static F fixed[64*H],main_table[64*H],first[64*H],expected[64*H],out[64*H],lut[32513];
static Ef scratch[18*H],bus[H],chunks[2*H],delta[H];
void lane(unsigned i) {threadIdx.x=i%256;blockIdx.x=i/256;}
void check(F *a,F *b,unsigned i,unsigned row) {
    for(unsigned c=0;c<64;c++) if(a[c*H+i]!=b[c*H+i]) {
        fprintf(stderr,"lookup mismatch row %u col %u: %llu vs %llu\n",row,c,a[c*H+i],b[c*H+i]);
        std::abort();
    }
}
int main() {
    unsigned error=0;
    Ef p[7]={},q[7]={};
    // Inactive 0/0, active pole, zero-gap inverse and terminal error.
    case_first(fixed,main_table,p,out,scratch,bus,chunks,1,H,&error);
    assert(!error && zero(bus[0]) && !inverse(0));
    fixed[16*H]=1;
    case_first(fixed,main_table,p,out,scratch,bus,chunks,1,H,&error);
    assert(error==1);
    fixed[16*H]=0;
    error=0;
    bus[0]=one;
    lookup_totals(bus,p,1,0,1,&error);
    assert(error==8 && zero(bus[0]));
    error=0;
    unsigned count,n;
    if(!fread(&count,4,1,stdin)) return 0;
    if(count==~0u) {
        unsigned h,slots,ops,nc;
        read(&h,1); read(&slots,1); read(&ops,1); read(&nc,1);
        std::vector<F> src(64*h),ref(64*h),dst(64*h),work(3*h*slots);
        std::vector<ulonglong2> code(ops),blocks(h);
        std::vector<Ef> constants(nc),tmp(12*h),steps(h);
        std::vector<unsigned> order(h);
        read(order.data(),h); read(blocks.data(),h); read(code.data(),ops);
        read(constants.data(),nc); read(src.data(),64*h); read(ref.data(),64*h);
        for(unsigned i=0;i<h;i++) {
            lane(i);
            rvm_aux(src.data(),order.data(),blocks.data(),code.data(),constants.data(),
                    work.data(),dst.data(),tmp.data(),steps.data(),h,slots,&error);
        }
        Ef prefix={};
        for(unsigned i=0;i<h;i++) {
            put(dst.data()+i,h,0,prefix);
            prefix=add(prefix,steps[i]);
        }
        assert(!error && dst==ref);
        return 0;
    }
    read(&n,1); read(p,7); read(q,7); read(lut,32513);
    std::vector<Ef> cells(2*count);
    Ef sum1={},sum2={},acc=p[6];
    unsigned at=0,cell=0;
    while(at<n) {
        unsigned size,segments;
        read(&size,1); read(&segments,1);
        assert(size<=H && size && cell+segments<=count);
        std::vector<unsigned> desc(4*segments);
        if(segments) read(desc.data(),4*segments);
        for(F *t:{fixed,main_table,first,expected})
            for(unsigned c=0;c<64;c++) read(t+c*H,size);
        if(count) {
            std::fill_n(out,64*H,0);
            std::fill_n(delta,H,Ef{});
            for(unsigned i=0;i<size;i++) {
                lane(i); case_first(fixed,main_table,p,out,scratch,bus,chunks,size,H,&error);
            }
            for(unsigned i=0;i<segments;i++) {
                lane(i); case_segments(desc.data(),p,chunks,out,cells.data()+2*cell,delta,segments,H);
            }
            cell+=segments;
            for(unsigned i=0;i<size;i++) {
                lane(i); case_wires(fixed,cells.data(),out,delta,count,size,H,&error);
                put(out+i,H,0,sum1);
                if(at+i) put(out+i,H,3,acc);
                check(out,first,i,at+i);
                sum1=add(sum1,bus[i]); acc=add(acc,delta[i]);
            }
        }
        std::fill_n(out,64*H,0);
        for(unsigned i=0;i<size;i++) {
            lane(i);
            if(count) case_second(fixed,main_table,first,q,out,scratch,bus,size,H,&error);
            else sp1_second(fixed,main_table,first,q,lut,out,scratch,bus,&error);
            put(out+i,H,0,sum2);
            check(out,expected,i,at+i);
            sum2=add(sum2,bus[i]);
        }
        assert(!error);
        at+=size;
    }
    assert(cell==count && zero(sum1) && zero(sum2) && (!count||zero(acc)));
}
