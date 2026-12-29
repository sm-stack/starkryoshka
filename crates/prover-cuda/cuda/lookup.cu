// Column-major lookup witnesses. All products (including subtractions
// from zero) go through the canonical Goldilocks operations.
namespace lookup {
#ifdef __CUDACC__
constexpr unsigned CASE_H=1<<19, SP1_H=1<<20;
#else
// The standalone host simulator streams one stripe at a time.
constexpr unsigned H=4096, CASE_H=H, SP1_H=H;
#endif
constexpr Ef one={1,0,0};

DEVICE F inverse(F v) {
    F a=1;
    #pragma unroll 1
    for(F k=P-2;k;k>>=1) {
        if(k&1) a=mul(a,v);
        v=mul(v,v);
    }
    return a; // zero maps to zero
}
DEVICE bool zero(Ef x) {return !(x.a|x.b|x.c);}
DEVICE Ef reciprocal(Ef v) {
    F a=v.a,b=v.b,c=v.c,d=add(a,c);
    F x=sub(mul(d,d),mul(b,add(b,c)));
    F y=sub(mul(c,add(b,c)),mul(b,d));
    F z=sub(mul(b,b),mul(c,d));
    return scaled({x,y,z},inverse(add(mul(a,x),add(mul(c,y),mul(b,z)))));
}
DEVICE void put(F *dst,unsigned h,unsigned c,Ef v) {
    dst[c*h]=v.a; dst[(c+1)*h]=v.b; dst[(c+2)*h]=v.c;
}
DEVICE Ef get(const F *src,unsigned h,unsigned c) {
    return {src[c*h],src[(c+1)*h],src[(c+2)*h]};
}

// Accumulate a small group as one rational function. The destination
// temporarily holds numerator * product of all preceding group denominators.
struct Batch {
    F *out;
    Ef *scratch;
    unsigned h, start;
    Ef total=one,num={},den=one;
    DEVICE void term(Ef x,Ef y) {
        num=add(mul(num,y),mul(x,den));
        den=mul(den,y);
    }
    DEVICE void group(unsigned j) {
        put(out,h,start+3*j,mul(num,total));
        scratch[j*h]=den;
        total=mul(total,den);
        num={}; den=one;
    }
    DEVICE Ef finish(unsigned groups,unsigned *error) {
        if(zero(total)) atomicOr(error,1u);
        Ef inv=reciprocal(total),sum={};
        #pragma unroll 1
        for(int j=int(groups)-1;j>=0;j--) {
            unsigned col=start+3*j;
            Ef v=mul(get(out,h,col),inv);
            put(out,h,col,v);
            sum=add(sum,v);
            inv=mul(inv,scratch[j*h]);
        }
        return sum;
    }
};

DEVICE F binary(const F *x,unsigned n) {
    F v=0;
    while(n--) v=add(add(v,v),x[n*CASE_H]);
    return v;
}

// The builder emits contiguous SOURCE/NODE segments before any WIRE.
// Challenge layout: beta, address, gamma, z, w, rho, -quotient.
DEVICE Ef parts(const F *f,const F *m,const Ef *p,Ef &carry) {
    if(f[41*CASE_H]) {
        Ef value={};
        #pragma unroll 1
        for(int j=63;j>=0;j--) {
            value=mul(value,p[3]);
            value.a=add(value.a,m[j*CASE_H]);
        }
        Ef y=f[32*CASE_H]?one:(f[33*CASE_H]?p[4]:mul(p[4],p[4]));
        return mul(value,y);
    }
    if(!f[42*CASE_H]) return {};
    unsigned chunk=0;
    for(unsigned j=0;j<8;j++) if(f[(32+j)*CASE_H]) chunk=j;
    Ef z8=p[3],value={};
    for(int i=0;i<3;i++) z8=mul(z8,z8);
    #pragma unroll 1
    for(unsigned j=0;j<3;j++) {
        unsigned k=3*chunk+j;
        Ef scale=k<8?one:(k<16?p[4]:mul(p[4],p[4]));
        for(unsigned i=0;i<(k%8);i++) scale=mul(scale,z8);
        Ef v={},c={};
        #pragma unroll 1
        for(int i=7;i>=0;i--) {
            v=mul(v,p[3]); c=mul(c,p[3]);
            v.a=add(v.a,m[(8*j+i)*CASE_H]);
            c.a=add(c.a,sub(m[(24+8*j+i)*CASE_H],4096));
        }
        value=add(value,mul(v,scale));
        carry=add(carry,mul(c,scale));
    }
    return value;
}

extern "C" __global__ void case_first(const F *fixed,const F *main,const Ef *p,
        F *output,Ef *scratch,Ef *bus,Ef *parts_out,unsigned n,unsigned *error) {
    unsigned r=tid();
    if(r>=n) return;
    const F *f=fixed+r,*m=main+r;
    F *out=output+r;
    if(f[44*CASE_H]) {bus[r]={}; return;}
    Batch b{out,scratch+r,CASE_H,15};
    #pragma unroll 1
    for(unsigned i=0;i<24;i++) {
        F node=f[42*CASE_H],x=m[i*CASE_H],num=node,addr=0;
        if(i<16) {
            num=add(num,f[(16+i)*CASE_H]);
            addr=mul(sub(1,node),f[i*CASE_H]);
            if(i<8 && f[40*CASE_H]) x=binary(m+8*i*CASE_H,8);
            if((i==8||i==9) && f[56*CASE_H]) x=m[(32+i)*CASE_H];
            if(i==8 && f[57*CASE_H]) x=binary(m,64);
            if(f[50*CASE_H]) x=m[(36+i)*CASE_H];
        }
        if(node) x=m[(24+i)*CASE_H];
        if(i==0 && f[43*CASE_H]) {x=f[32*CASE_H]; num=sub(num,m[0]);}
        if(num) b.term({num,0,0},add(p[2],add(scaled(p[0],x),scaled(p[1],addr))));
        if(i&1) b.group(i/2);
    }
    bus[r]=b.finish(12,error);
    if(f[57*CASE_H]) out[60*CASE_H]=inverse(sub(EPS,binary(m+32*CASE_H,32)));
    if(f[41*CASE_H]||f[42*CASE_H]) {
        Ef carry={};
        parts_out[r]=parts(f,m,p,carry);
        parts_out[CASE_H+r]=carry;
    }
}

// One short segmented scan per cell. Segments are at most eight chunks.
extern "C" __global__ void case_segments(const unsigned *desc,const Ef *p,const Ef *chunks,
        F *out,Ef *cells,Ef *delta,unsigned count) {
    unsigned i=tid();
    if(i>=count) return;
    unsigned start=desc[4*i],end=desc[4*i+1];
    Ef rho=one,x=p[5],value={},carry={};
    for(unsigned k=desc[4*i+2];k;k>>=1) {
        if(k&1) rho=mul(rho,x);
        x=mul(x,x);
    }
    for(unsigned r=start;r<=end;r++) {
        put(out+r,CASE_H,6,rho); put(out+r,CASE_H,9,value); put(out+r,CASE_H,12,carry);
        value=add(value,chunks[r]); carry=add(carry,chunks[r+CASE_H]);
    }
    cells[2*i]=value; cells[2*i+1]=rho;
    if(desc[4*i+3]) delta[end]=sub(Ef{},mul(rho,add(value,add(carry,carry))));
}

extern "C" __global__ void case_wires(const F *fixed,const Ef *cells,F *out,
        Ef *delta,unsigned count,unsigned n,unsigned *error) {
    unsigned r=tid();
    if(r>=n || !fixed[44*CASE_H+r]) return;
    const F *f=fixed+r;
    Ef sum={};
    #pragma unroll 1
    for(unsigned j=0;j<4;j++) {
        Ef product=one;
        for(unsigned k=0;k<3;k++) {
            unsigned lane=3*j+k;
            Ef v=one;
            if(f[(16+lane)*CASE_H]) {
                F id=f[lane*CASE_H]-1-(k==2 ? 1u<<22 : 0);
                if(id>=count) {atomicOr(error,2u); return;}
                v=cells[2*id+(k==2)];
            }
            put(out+r,CASE_H,15+3*lane,v);
            product=mul(product,v);
        }
        if(f[(32+j)*CASE_H]) sum=add(sum,product);
    }
    delta[r]=sum;
}
extern "C" __global__ void case_second(const F *fixed,const F *main,const F *first,
        const Ef *p,F *out,Ef *scratch,Ef *bus,unsigned n,unsigned *error) {
    unsigned r=tid();
    if(r>=n) return;
    const F *f=fixed+r,*l=first+r;
    if(!(f[44*CASE_H]|f[46*CASE_H])) {bus[r]={}; return;}
    Batch b{out+r,scratch+r,CASE_H,3};
    #pragma unroll 1
    for(unsigned i=0;i<14;i++) {
        F num=i<12 ? sub(0,mul(f[44*CASE_H],f[(16+i)*CASE_H])) : mul(f[46*CASE_H],f[(1+i)*CASE_H]);
        if(num) {
            F addr=i<12?f[i*CASE_H]:add(f[12*CASE_H],i==13 ? 1u<<22 : 0);
            Ef v,carry={};
            if(i<12) v=get(l,CASE_H,15+3*i);
            else if(i==12) v=add(parts(f,main+r,p,carry),get(l,CASE_H,9));
            else v=get(l,CASE_H,6);
            b.term({num,0,0},add(p[2],add(mul(p[0],v),scaled(p[1],addr))));
        }
        if(i&1) b.group(i/2);
    }
    bus[r]=b.finish(7,error);
}

DEVICE unsigned limb(unsigned i,bool full) {
    return i<43 ? 84+i : (full ? 16+i-43 : 36+3*(8+i-43));
}
DEVICE F value(const F *m,const F *l,unsigned i) {
    unsigned col=i<20?i:(i<36?64+i-20:(i<80?i-16:i));
    return col<64 ? m[col*SP1_H] : l[(col-64)*SP1_H];
}
extern "C" __global__ void sp1_second(const F *fixed,const F *main,const F *first,
        const Ef *p,const F *lut,F *out,Ef *scratch,Ef *bus,unsigned *error) {
    unsigned r=tid();
    const F *f=fixed+r,*m=main+r,*l=first+r;
    unsigned op=1;
    for(;op<=26;op++) if(f[(48+op%8)*SP1_H] && f[(56+op/8)*SP1_H]) break;
    bool full=(op>=12&&op<=14)||op==26;
    unsigned part=(op-16)%5;
    unsigned cubes=full?8:(op>=16&&op<26?(part<2?4:(part==2?2:0)):0);
    Batch b{out+r,scratch+r,SP1_H,3};
    #pragma unroll 1
    for(unsigned t=0;t<125;t++) {
        F tag=0,mult=1,x;
        if(t<24) {x=value(m,l,t); tag=f[t*SP1_H]; mult=f[(t+24)*SP1_H];}
        else if(t<40) {x=value(m,l,37+3*(t-24)); tag=1;}
        else if(t<56) x=value(m,l,36+3*(t-40));
        else if(t<99) x=value(m,l,84+t-56);
        else if(t<112) {x=value(m,l,16+t-99); mult=f[63*SP1_H];}
        else if(t<120) {x=value(m,l,limb((t-112)*7+2,true)); tag=1; mult=f[63*SP1_H];}
        else if(t<124) {x=value(m,l,limb((t-120)*12+7,false)); tag=1; mult=!full&&t-120<cubes;}
        else {x=f[61*SP1_H]; tag=f[62*SP1_H]; mult=value(m,l,127);}
        if(mult) b.term({mult,0,0},add(p[2],add(scaled(p[0],x),scaled(p[1],tag))));
        if(t%7==6 || t==124) b.group(t/7);
    }
    bus[r]=b.finish(18,error);
    for(unsigned j=0;j<cubes && j<7;j++) {
        unsigned pos=full ? j*7+1 : j*12+6;
        F hi=value(m,l,limb(pos+1,full));
        if(hi>32512) {atomicOr(error,4u); return;}
        out[(57+j)*SP1_H+r]=mul(value(m,l,limb(pos,full)),lut[hi]);
    }
}

// Selector-specialized bytecode. Opcode 7 appends a numerator and a
// denominator to the current pair. Unlike Case A, every pole is checked.
extern "C" __global__ void rvm_aux(const F *main,const unsigned *order,
        const ulonglong2 *blocks,const ulonglong2 *code,const Ef *constants,
        F *work,F *out,Ef *scratch,Ef *bus,unsigned h,unsigned slots,unsigned *error) {
    unsigned r=order[tid()];
    ulonglong2 block=blocks[tid()];
    code+=unsigned(block.x);
    constants+=block.y;
    F *reg=work+(tid()/32)*96*slots+(tid()%32);
    Batch b{out+r,scratch+r,h,20};
    Ef v={},previous={};
    unsigned terms=0;
    #pragma unroll 1
    for(unsigned pc=0;pc<unsigned(block.x>>32);pc++) {
        ulonglong2 inst=code[pc];
        unsigned op=unsigned(inst.x)&65535,dst=unsigned(inst.x>>16)&65535;
        Ef last=v;
        if(op>=16) {
            unsigned col=op-16,i=r+col/64;
            v={col==84 ? F(r) : (i<h ? main[(col%64)*h+i] : 0),0,0};
        } else {
            Ef x=operand(unsigned(inst.x>>32)&65535,last,previous,constants,reg);
            Ef y=operand(unsigned(inst.x>>48),last,previous,constants,reg);
            if(op==1) v=add(x,y);
            else if(op==2) v=sub(x,y);
            else if(op==6) v=x;
            else if(op==7) {
                b.term(x,y);
                if(terms&1) b.group(terms/2);
                terms++;
                v={};
            } else {
                v=op==3 ? scaled(x,y.a) : mul(x,y);
                v=add(v,operand(unsigned(inst.y)&65535,last,previous,constants,reg));
            }
        }
        previous=last;
        if(dst!=0x7fff) { F *p=reg+96*dst; p[0]=v.a; p[32]=v.b; p[64]=v.c; }
    }
    bus[r]=b.finish(12,error);
}

DEVICE Ef scan_warp(Ef x) {
    #pragma unroll
    for(int d=1;d<32;d*=2) {
        Ef y={__shfl_up_sync(~0u,x.a,d),__shfl_up_sync(~0u,x.b,d),__shfl_up_sync(~0u,x.c,d)};
        if((threadIdx.x&31)>=d) x=add(x,y);
    }
    return x;
}
extern "C" __global__ void lookup_scan(Ef *v,Ef *totals,unsigned n) {
    __shared__ Ef sums[8];
    unsigned lane=threadIdx.x&31,warp=threadIdx.x>>5;
    Ef x=tid()<n?v[tid()]:Ef{};
    Ef prefix=scan_warp(x);
    if(lane==31) sums[warp]=prefix;
    __syncthreads();
    if(!warp) {
        Ef s=scan_warp(lane<8?sums[lane]:Ef{});
        if(lane<8) sums[lane]=s;
    }
    __syncthreads();
    if(tid()<n) v[tid()]=add(sub(prefix,x),warp?sums[warp-1]:Ef{});
    if(threadIdx.x==255) totals[blockIdx.x]=sums[7];
}
// At most 4096 tile totals. Only the dedicated buses must close here.
extern "C" __global__ void lookup_totals(Ef *totals,const Ef *params,unsigned tiles,
        unsigned arithmetic,unsigned check,unsigned *error) {
    Ef sum=arithmetic?params[6]:Ef{};
    for(unsigned i=0;i<tiles;i++) {
        Ef x=totals[i];
        totals[i]=sum;
        sum=add(sum,x);
    }
    if(check && !zero(sum)) atomicOr(error,8u);
}
extern "C" __global__ void lookup_store(const Ef *v,const Ef *totals,F *out,
        unsigned h,unsigned n,unsigned arithmetic) {
    if(tid()<n && (!arithmetic || tid()))
        put(out+tid(),h,3*arithmetic,add(v[tid()],totals[blockIdx.x]));
}
} // namespace lookup
