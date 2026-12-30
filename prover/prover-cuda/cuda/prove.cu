// The general path uses one length-2^a DIF per coset per limb.
// Planes are contiguous. Coset c evaluates on (7 * omega^c) <omega^R>.
// Coefficients j+k*stride of the coset at base, times the same power of its
// shift. The stride is a multiple of the low table's length, so all of them
// share one low power and step through the high table.
struct Scaled {
    const F *in,*high;
    F low;
    unsigned stride,step;
    DEVICE Scaled(const F *src,const F *powers,unsigned base,unsigned j,unsigned stride,
                  unsigned a,unsigned b) : stride(stride) {
        unsigned split=a/2, size=1u<<split;
        const F *p=powers+((base&((1u<<b)-1))>>a)*(size+(1u<<(a-split)));
        in=src+((base>>b)<<a)+j;
        low=p[j&(size-1)];
        high=p+size+(j>>split);
        step=stride>>split;
    }
    DEVICE F operator[](unsigned k) const {
        return mul(in[k*stride],mul(low,high[k*step]));
    }
};

// Domains of 1024 coefficients per coset go straight to the tiled pass.
extern "C" __global__ void scale_cosets(const F *in,const F *powers,const F *,
                                       F *code,unsigned a,unsigned b) {
    unsigned n=1u<<a, j=tid()&(n-1);
    code[tid()]=Scaled(in,powers,tid()-j,j,n,a,b)[0];
}

// Scale and finish the first log2(R) DIF stages in one pass, so every
// later global pass is radix 16. A lane owns R coefficients at stride n/R.
template<int R>
DEVICE void scale_dif(const F *in,const F *powers,const F *tw,F *code,unsigned a,unsigned b) {
    unsigned stride=(1u<<a)/R, j=tid()&(stride-1), base=(tid()-j)*R;
    F v[R];
    {
        Scaled x(in,powers,base,j,stride,a,b);
        #pragma unroll
        for(unsigned k=0;k<R;k++) v[k]=x[k];
    }
    dif(v,tw,stride,j);
    #pragma unroll
    for(unsigned k=0;k<R;k++) code[base+j+k*stride]=v[k];
}
extern "C" __global__ void scale_dif2(const F *in,const F *powers,const F *tw,
                                     F *code,unsigned a,unsigned b) {
    scale_dif<2>(in,powers,tw,code,a,b);
}
extern "C" __global__ void scale_dif4(const F *in,const F *powers,const F *tw,
                                     F *code,unsigned a,unsigned b) {
    scale_dif<4>(in,powers,tw,code,a,b);
}
extern "C" __global__ void __maxnreg__(64) scale_dif8(const F *in,const F *powers,
                                     const F *tw,F *code,unsigned a,unsigned b) {
    scale_dif<8>(in,powers,tw,code,a,b);
}

// The half-warp exchange of dif_global on scaled coefficients. The input
// is never written, so the loads and stores need no __syncwarp.
extern "C" __global__ void __maxnreg__(64) scale_dif16(const F *in,const F *powers,
                                     const F *tw,F *code,unsigned a,unsigned b) {
    unsigned half=(threadIdx.x>>4)&1, lane=(tid()>>5)*16+(tid()&15);
    unsigned stride=(1u<<a)/16, j=lane&(stride-1), base=(lane-j)*16;
    F v[8];
    {
        Scaled x(in,powers,base,j,stride,a,b);
        #pragma unroll
        for(unsigned k=0;k<4;k++) {
            unsigned z=k+4*half;
            F c=x[z], d=x[z+8];
            F l=add(c,d), h=limb_mul(sub(c,d),tw[(8+z)*stride+j]);
            F other=__shfl_xor_sync(~0u,half ? l : h,16);
            v[k]=half ? other : l;
            v[k+4]=half ? h : other;
        }
    }
    dif(v,tw,stride,j);
    #pragma unroll
    for(unsigned k=0;k<8;k++) code[base+j+(8*half+k)*stride]=v[k];
}

// A natural domain index is a coset number in the low b-a bits,
// followed by a bit-reversed offset in that coset.
DEVICE unsigned position(unsigned j,unsigned a,unsigned b) {
    unsigned col=j&((1u<<(b-a))-1);
    return (col<<a) | (__brev(j>>(b-a))>>(32-a));
}
extern "C" __global__ void whir_extension(const F *code,const F *keys,F *tree,
                                         unsigned a,unsigned b) {
    unsigned base=position(tid(),a,b);
    F s[16]={}, head[4];
    s[12]=0x4c45414600000001ULL;
    #pragma unroll 1
    for(unsigned block=0;block<4;block++) {
        #pragma unroll
        for(unsigned j=0;j<4;j++) {
            unsigned i=base+(__brev(4*block+j)>>28);
            #pragma unroll
            for(unsigned l=0;l<3;l++) s[3*j+l]=code[i+(l<<b)];
        }
        #pragma unroll
        for(int j=0;j<4;j++) head[j]=s[j];
        poseidon(s,keys);
    }
    #pragma unroll
    for(int j=0;j<4;j++) tree[4*tid()+j]=add(s[j],head[j]);
}

extern "C" __global__ void open_rows(const F *code,const F *ids,F *out,
                                    unsigned a,unsigned b,unsigned degree,unsigned count) {
    if(tid()>=count) return;
    unsigned j=tid()/degree, limb=tid()%degree;
    unsigned index=unsigned(ids[j/16])+((j%16)<<(b-4));
    out[tid()]=code[position(index,a,b)+(limb<<b)];
}

// Offsets are in digests, relative to the start of the bottom level.
extern "C" __global__ void open_nodes(const F *tree,const F *offsets,F *out,unsigned count) {
    if(tid()<count) out[tid()]=tree[4*offsets[tid()/4]+tid()%4];
}

extern "C" __global__ void whir_messages(const Ef *table,const Ef *weights,Ef *partial) {
    unsigned t=2*blockIdx.y;
    Ef x=restrict_pair(table+2*tid(),t), y=restrict_pair(weights+2*tid(),t);
    block_sum(mul(x,y),partial+blockIdx.y*gridDim.x+blockIdx.x);
}

// Keep the final codeword for openings and hash the same tile in shared
// memory. The low b-a bits of the natural leaf index identify the coset.
extern "C" __global__ void finish_base(F *code,const F *tw,const F *keys,
                                          F *tree,unsigned a,unsigned b) {
    __shared__ __align__(16) F tile[1024];
    code+=1024*blockIdx.x;
    finish_tile<64>(code,tw,tile);
    #pragma unroll
    for(unsigned j=0;j<1024;j+=64) code[threadIdx.x+j]=tile[threadIdx.x+j];
    unsigned coset=tid()>>(a-4), row=__brev(tid())>>(36-a);
    F s[16];
    #pragma unroll
    for(unsigned j=0;j<16;j++) s[j]=tile[16*threadIdx.x+(__brev(j)>>28)];
    compress(s,LEAF16,keys,tree+4*((row<<(b-a))+coset));
}

// Dense WHIR sessions fold interleaved triples. The LDE consumes planes.
extern "C" __global__ void whir_planes(const Ef *src,F *dst,unsigned n) {
    unsigned i=tid();
    if(i<n) {
        Ef x=src[i];
        dst[i]=x.a; dst[i+n]=x.b; dst[i+2*n]=x.c;
    }
}

// First block of a tensor opening, after all four coins are fixed.
extern "C" __global__ void whir_fold_base(const F *w,const F *s,const Ef *weights,
                                            Ef *dst,unsigned n) {
    unsigned i=tid();
    if(i>=n) return;
    Ef v={};
    #pragma unroll 1
    for(unsigned k=0;k<16;k++) {
        F x=w[16*i+k], y=s[16*i+k];
        Ef p=weights[k],q=weights[k+16];
        v=add(v,add(Ef{mul(x,p.a),mul(x,p.b),mul(x,p.c)},
                    Ef{mul(y,q.a),mul(y,q.b),mul(y,q.c)}));
    }
    dst[i]=v;
}

DEVICE Ef scaled(Ef x, F y) { return {mul(x.a,y),mul(x.b,y),mul(x.c,y)}; }

// Contract each column once per row, reducing the initial claim at the
// same time. Both the row weights and the projection stay live for folding.
extern "C" __global__ void whir_project(const F *w,const F *s,const Ef *cols,
        const Ef *rows,Ef *table,Ef *partial,unsigned n,unsigned count) {
    unsigned i=tid();
    Ef v={};
    #pragma unroll 1
    for(unsigned c=0;c<count;c++) {
        unsigned j=c*n+i;
        v=add(v,add(scaled(cols[c],w[j]),scaled(cols[count+c],s[j])));
    }
    table[i]=v;
    block_sum(mul(v,rows[i]),partial+blockIdx.x);
}

extern "C" __global__ void whir_tensor(const Ef *vectors,Ef *out,
        unsigned rows,unsigned cols,unsigned terms) {
    unsigned i=tid(), r=i%rows, c=i/rows;
    Ef v={};
    for(unsigned t=0;t<terms;t++,vectors+=rows+cols)
        v=add(v,mul(vectors[r],vectors[rows+c]));
    out[i]=v;
}

// Factor x^i into x^(i%1024) and (x^1024)^(i/1024). The latter
// absorbs gamma^j. This bounds storage by O(queries * sqrt(n)).
extern "C" __global__ void whir_powers(const Ef *points,Ef *powers,unsigned stride) {
    unsigned j=blockIdx.y, i=tid();
    if(i>=stride) return;
    Ef x=points[2*j], v=i<1024 ? Ef{1,0,0} : points[2*j+1];
    for(unsigned k=i<1024 ? i : (i-1024)*1024;k;k>>=1) {
        if(k&1) v=mul(v,x);
        x=mul(x,x);
    }
    powers[j*stride+i]=v;
}
DEVICE Ef progression(const Ef *p,unsigned i) {
    Ef lo=p[i%1024],hi=p[1024+i/1024];
    return (lo.b|lo.c) ? mul(lo,hi) : scaled(hi,lo.a);
}
extern "C" __global__ void whir_combine(Ef *weights,const Ef *powers,
        unsigned stride,unsigned terms) {
    Ef v=weights[tid()];
    #pragma unroll 1
    for(unsigned j=0;j<terms;j++,powers+=stride)
        v=add(v,progression(powers,tid()));
    weights[tid()]=v;
}
extern "C" __global__ void whir_ood(const Ef *table,const Ef *powers,Ef *partial) {
    block_sum(mul(table[tid()],progression(powers,tid())),partial+blockIdx.x);
}
