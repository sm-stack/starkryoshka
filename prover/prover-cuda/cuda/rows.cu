// Compact dedicated tables hold four groups of 64 base columns. Expand
// each to 64+20 lanes on the first fold only. At the boundary the shifted
// pair is (last,0), even if another column follows it in memory.
DEVICE ulonglong2 base_pair(const F *src,const F *t0,const F *t1,const F *t2,const F *t3, unsigned col, unsigned row,
                            unsigned height, unsigned mode) {
    unsigned shift=0;
    if(mode==3) {
        unsigned t=col/84, lane=col%84;
        src=t==0?t0:(t==1?t1:(t==2?t2:t3));
        shift=lane/64;
        col=lane%64;
    } else if(mode==4) {
        // Generic: main, shifted main, sums, inverse triples, shifted sums,
        // then the compact selector table. INV = 20.
        if(col<84) { src=t0; shift=col/64; col%=64; }
        else if(col<126) {
            src=t1;
            shift=col>=123;
            col=shift?col-123:(col<87?col-84:col-87+20);
        } else col-=126;
    } else if(mode==2) {
        unsigned lane=col%84;
        shift=lane/64;
        col=64*(col/84)+lane%64;
    }
    unsigned i=row+shift;
    const F *p=src+col*height+i;
    return {p[0],i+1==height ? 0ULL : p[1]};
}

// All 32 lanes read the same instruction. Keep the two most recent
// results in registers. Older live values use warp-transposed scratch.
DEVICE Ef operand(unsigned id, Ef last, Ef previous, const Ef *constants, const F *slots, bool scalar=false) {
    if (id == 0x7fff) return last;
    if (id == 0x7ffe) return previous;
    if (id & 0x8000) return constants[id & 0x7fff];
    const F *v = slots + 96*id;
    if(scalar) return {v[0],0,0};
    return {v[0],v[32],v[64]};
}

extern "C" __global__ void row_samples(const F *src,const F *t0,const F *t1,const F *t2,const F *t3, const Ef *eq,
        const ulonglong2 *blocks, const ulonglong2 *program, const Ef *constants,
        F *work, Ef *partial, unsigned slots, unsigned mode, unsigned skip,
        unsigned count, unsigned first) {
    // Global descriptors, weights and partials, but wave-local scratch.
    unsigned index=first+blockIdx.x, t=index/count;
    Ef *out=partial+index;
    if ((skip>>t)&1) {
        if (!threadIdx.x) *out=Ef{};
        return;
    }
    unsigned b=index%count, row=b*256+threadIdx.x, height=count*512;
    ulonglong2 block=blocks[b];
    program+=unsigned(block.x);
    constants+=block.y;
    F *reg=work+(tid()/32)*96*slots+(tid()%32);
    Ef v={}, previous={};
    #pragma unroll 1
    for(unsigned pc=0;pc<unsigned(block.x>>32);pc++) {
        ulonglong2 inst=program[pc];
        unsigned op=unsigned(inst.x)&65535, dst=unsigned(inst.x>>16)&65535;
        // Bits 16..18 describe the three operands for the base
        // round only. A scalar temporary writes one scratch plane.
        unsigned mask=mode ? unsigned(inst.y>>16) : 0;
        unsigned c=unsigned(inst.y)&65535;
        Ef last=v;
        if (op>=16) {
            if (mode) {
                ulonglong2 p=base_pair(src,t0,t1,t2,t3,op-16,2*row,height,mode);
                v={add(p.x,mul(sub(p.y,p.x),t)),0,0};
            } else {
                const Ef *p=reinterpret_cast<const Ef*>(src)+(op-16)*height+2*row;
                v=restrict_pair(p,t);
            }
        } else {
            Ef x=operand(unsigned(inst.x>>32)&65535,last,previous,constants,reg,mask&1);
            Ef y=operand(unsigned(inst.x>>48),last,previous,constants,reg,mask&2);
            if(mask==7) {
                F z=x.a;
                if(op==1) z=add(z,y.a);
                else if(op==2) z=sub(z,y.a);
                else if(op==5) {
                    z=add(z,y.a);
                    F z2=mul(z,z),z3=mul(z2,z);
                    z=mul(mul(z3,z3),z);
                } else if(op!=6) {
                    z=mul(z,y.a);
                    if(c!=0x8000) z=add(z,operand(c,last,previous,constants,reg,true).a);
                }
                v={z,0,0};
            }
            else if (op==1) v=add(x,y);
            else if (op==2) v=sub(x,y);
            else if (op==5) {
                x.a=add(x.a,y.a);
                Ef x2=mul(x,x), x3=mul(x2,x);
                v=mul(mul(x3,x3),x);
            } else if (op==6) v=x;
            else {
                if(op==3 || (mask&2)) v={mul(x.a,y.a),mul(x.b,y.a),mul(x.c,y.a)};
                else if(mask&1) v={mul(x.a,y.a),mul(x.a,y.b),mul(x.a,y.c)};
                else v=mul(x,y);
                if (c!=0x8000)
                    v=add(v,operand(c,last,previous,constants,reg,mask&4));
            }
        }
        previous=last;
        if (dst!=0x7fff) {
            F *p=reg+96*dst;
            p[0]=v.a; if(mask!=7) {p[32]=v.b; p[64]=v.c;}
        }
    }
    block_sum(mul(eq[row],v),out);
}

extern "C" __global__ void row_fold_base(const F *src,const F *t0,const F *t1,const F *t2,const F *t3, Ef *dst, const Ef *coin,
        unsigned cells, unsigned pairs, unsigned mode) {
    unsigned i=tid();
    if(i>=cells) return;
    ulonglong2 p=base_pair(src,t0,t1,t2,t3,i/pairs,2*(i%pairs),2*pairs,mode);
    F d=sub(p.y,p.x);
    dst[i]={add(p.x,mul(coin->a,d)),mul(coin->b,d),mul(coin->c,d)};
}
