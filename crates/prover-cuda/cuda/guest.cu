// leanVM words are raw binary limbs, including values >= P. Pack each
// group of three into four 48-bit lanes before doing field arithmetic.
extern "C" __global__ void guest_leaves(const F *rows,const F *keys,F *out,
                                          unsigned width,unsigned count) {
    if(tid()>=count) return;
    const F *row=rows+width*tid();
    F s[16]={}, head[4];
    s[12]=0x4c45414e00000001ULL;
    s[13]=width;
    #pragma unroll 1
    for(unsigned k=0;k<width;k+=9) {
        #pragma unroll
        for(unsigned j=0;j<3;j++) {
            unsigned i=k+3*j;
            F a=i<width ? row[i] : 0;
            F b=i+1<width ? row[i+1] : 0;
            F c=i+2<width ? row[i+2] : 0;
            s[4*j]=a&0xffffffffffffULL;
            s[4*j+1]=(a>>48)|((b&0xffffffffULL)<<16);
            s[4*j+2]=(b>>32)|((c&0xffffULL)<<32);
            s[4*j+3]=c>>16;
        }
        #pragma unroll
        for(int j=0;j<4;j++) head[j]=s[j];
        poseidon(s,keys);
    }
    #pragma unroll
    for(int j=0;j<4;j++) out[4*tid()+j]=add(head[j],s[j]);
}

extern "C" __global__ void guest_nodes(const F *in,const F *keys,F *out,unsigned count) {
    if(tid()>=count) return;
    F s[16]={};
    #pragma unroll
    for(int i=0;i<8;i++) s[i]=in[8*tid()+i];
    s[12]=0x4c45414e00000002ULL;
    poseidon(s,keys);
    #pragma unroll
    for(int i=0;i<4;i++) out[4*tid()+i]=add(s[i],in[8*tid()+i]);
}

extern "C" __global__ void guest_grind(const F *capacity,const F *keys,F *best,F start,F mask) {
    F n=start+tid(),s[16]={};
    s[0]=n&0xffffffffffffULL;
    s[1]=n>>48;
    s[4]=4;
    #pragma unroll
    for(int i=0;i<4;i++) s[12+i]=capacity[i];
    poseidon(s,keys);
    submit_min((s[0]&mask) ? ~0ULL : n,best);
}

// Preserve all binary limbs, including values above the Goldilocks modulus.
extern "C" __global__ void guest_rows(const F *code,const F *ids,F *out,
                                        unsigned width,unsigned count) {
    unsigned i=tid();
    if(i<count) out[i]=code[width*ids[i/width]+i%width];
}

// Binary novel-basis FFT. The basis is row-major [depth][mu].
// No Goldilocks reduction is valid for these limbs.
namespace guest_fft {
DEVICE F twist(const F *basis,unsigned mu,unsigned bit,unsigned block) {
    F t=0;
    for(unsigned i=bit+1;block;i++,block>>=1)
        if(block&1) t^=basis[i*mu+bit];
    return t;
}
DEVICE F fold_high(F h) {return h^(h<<1)^(h<<3)^(h<<4);}
DEVICE F shift(F v,unsigned bits) {
    if(!bits) return v;
    F hi=v>>(64-bits);
    // bits <= 60, so the reduction polynomial adds at most four bits.
    return (v<<bits)^fold_high(hi);
}
template<unsigned B>
DEVICE F entry(F t,unsigned i) {
    F v=0,x=shift(t,(i>>B)*B);
    #pragma unroll
    for(unsigned k=0;k<B;k++) {
        if((i>>k)&1) v^=x;
        x=(x<<1)^(0x1b*(x>>63));
    }
    return v;
}
template<unsigned B>
DEVICE F product(const F *table,F v) {
    F x=0;
    #pragma unroll
    for(unsigned j=0;j<64/B;j++) {
        x^=table[(j<<B)+(v&((1<<B)-1))];
        v>>=B;
    }
    return x;
}

extern "C" __global__ void guest_replicate(const F *message,F *out,unsigned len) {
    out[tid()]=message[tid()%len];
}

// Each CTA handles 256 consecutive row pairs within a single twist.
extern "C" __global__ void guest_bytes(F *code,const F *basis,unsigned mu,
                                        unsigned bit,unsigned width) {
    __shared__ F table[8*256];
    unsigned group=blockIdx.x>>(bit-8);
    unsigned row=blockIdx.x*256+(group<<bit);
    F t=twist(basis,mu,bit,group);
    for(unsigned i=threadIdx.x;i<2048;i+=256) table[i]=entry<8>(t,i);
    __syncthreads();
    for(unsigned i=threadIdx.x;i<48*256;i+=256) {
        unsigned a=(row+i/48)*width+i%48+(width==64?4:0), b=a+(width<<bit);
        F x=code[a],y=code[b];
        x^=product<8>(table,y);
        code[a]=x; code[b]=y^x;
    }
}

// Fuse up to four layers. A CTA owns a 16 x 48 tile strided by
// 2^low rows, with a separate nibble table for every internal node.
// A short final transform (mu=5) uses a two-row tile in its high pass.
extern "C" __global__ void guest_nibbles(F *code,const F *basis,unsigned mu,
        unsigned low,unsigned layers,unsigned width) {
    __shared__ F tables[15*256],tile[16*48];
    unsigned size=1u<<layers, group=blockIdx.x>>low;
    unsigned row=(group<<(low+layers))+(blockIdx.x&((1u<<low)-1));
    unsigned lane=threadIdx.x, offset=width==64?4:0;
    for(unsigned i=lane;i<size*48;i+=256)
        tile[i]=code[(row+((i/48)<<low))*width+offset+i%48];
    for(unsigned level=0;level<layers;level++) {
        unsigned bit=low+layers-1-level;
        for(unsigned j=0;j<(1u<<level);j++) {
            unsigned node=(1u<<level)-1+j;
            F t=twist(basis,mu,bit,(group<<level)+j);
            tables[node*256+lane]=entry<4>(t,lane);
        }
    }
    __syncthreads();
    for(unsigned level=0;level<layers;level++) {
        unsigned step=(size>>(level+1))*48;
        for(unsigned i=lane;i<size*24;i+=256) {
            unsigned j=i/step,node=(1u<<level)-1+j;
            unsigned a=i+j*step,b=a+step;
            F y=tile[b],x=tile[a]^product<4>(tables+256*node,y);
            tile[a]=x; tile[b]=y^x;
        }
        __syncthreads();
    }
    for(unsigned i=lane;i<size*48;i+=256)
        code[(row+((i/48)<<low))*width+offset+i%48]=tile[i];
}
} // namespace guest_fft
