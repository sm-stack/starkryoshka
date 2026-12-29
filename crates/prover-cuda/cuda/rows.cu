// One program per 256 consecutive pairs. Every warp follows the same
// straight-line AIR. Scratch is private per lane, transposed within the
// warp for coalesced accesses. The most recent result stays in registers.
DEVICE Ef operand(unsigned id, Ef last, const Ef *constants, const F *slots) {
    if (id == 0x7fff) return last;
    if (id & 0x8000) return constants[id & 0x7fff];
    const F *v = slots + 96*id;
    return {v[0],v[32],v[64]};
}

extern "C" __global__ void row_samples(const F *src, const Ef *eq,
        const ulonglong2 *blocks, const ulonglong2 *program, const Ef *constants,
        F *work, Ef *partial, unsigned slots, unsigned base, unsigned skip) {
    unsigned t=blockIdx.y, pairs=gridDim.x*256;
    Ef *out=partial+t*gridDim.x+blockIdx.x;
    if ((skip>>t)&1) {
        if (!threadIdx.x) *out=Ef{};
        return;
    }
    ulonglong2 block=blocks[blockIdx.x];
    program+=unsigned(block.x);
    constants+=block.y;
    unsigned i=t*pairs+tid();
    F *reg=work+(i/32)*96*slots+(i%32);
    Ef v={};
    #pragma unroll 1
    for(unsigned pc=0;pc<unsigned(block.x>>32);pc++) {
        ulonglong2 inst=program[pc];
        unsigned op=unsigned(inst.x)&65535, dst=unsigned(inst.x>>16)&65535;
        if (op>=16) {
            unsigned pos=2*((op-16)*pairs+tid());
            if (base) {
                F a=src[pos];
                v={add(a,mul(sub(src[pos+1],a),t)),0,0};
            } else {
                v=restrict_pair(reinterpret_cast<const Ef*>(src)+pos,t);
            }
        } else {
            Ef x=operand(unsigned(inst.x>>32)&65535,v,constants,reg);
            Ef y=operand(unsigned(inst.x>>48),v,constants,reg);
            if (op==1) v=add(x,y);
            else if (op==2) v=sub(x,y);
            else if (op==5) {
                x.a=add(x.a,y.a);
                Ef x2=mul(x,x), x3=mul(x2,x);
                v=mul(mul(x3,x3),x);
            } else if (op==6) v=x;
            else {
                Ef c=operand(unsigned(inst.y),v,constants,reg);
                Ef z=op==3 ? Ef{mul(x.a,y.a),mul(x.b,y.a),mul(x.c,y.a)} : mul(x,y);
                v=add(z,c);
            }
        }
        if (dst!=0x7fff) {
            F *p=reg+96*dst;
            p[0]=v.a; p[32]=v.b; p[64]=v.c;
        }
    }
    block_sum(mul(eq[tid()],v),out);
}

extern "C" __global__ void row_fold_base(const F *src, Ef *dst, const Ef *coin, unsigned cells) {
    unsigned i=tid();
    if(i>=cells) return;
    F x=src[2*i], d=sub(src[2*i+1],x);
    dst[i]={add(x,mul(coin->a,d)),mul(coin->b,d),mul(coin->c,d)};
}
