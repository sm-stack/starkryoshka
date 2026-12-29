// The general path uses one length-2^a DIF per coset per limb.
// Planes are contiguous. Coset c evaluates on (7 * omega^c) <omega^R>.
extern "C" __global__ void scale_cosets(const F *in, const F *powers, F *code,
                                       unsigned a, unsigned b) {
    unsigned n=1u<<a, split=a/2, low=1u<<split;
    unsigned i=tid()&(n-1), coset=(tid()&((1u<<b)-1))>>a;
    const F *p=powers+coset*(low+(n>>split));
    F factor=mul(p[i&(low-1)],p[low+(i>>split)]);
    code[tid()]=mul(in[(tid()>>b)*n+i],factor);
}

// At most three leading binary stages before the radix-16 and tiled passes.
extern "C" __global__ void dif_pair(F *code,const F *tw,unsigned half) {
    unsigned j=tid()&(half-1), i=2*tid()-j;
    F x=code[i], y=code[i+half];
    code[i]=add(x,y);
    code[i+half]=limb_mul(sub(x,y),tw[half+j]);
}

// A natural domain index is a coset number in the low b-a bits,
// followed by a bit-reversed offset in that coset.
DEVICE unsigned position(unsigned j,unsigned a,unsigned b) {
    unsigned col=j&((1u<<(b-a))-1);
    return (col<<a) | (__brev(j>>(b-a))>>(32-a));
}
extern "C" __global__ void whir_base(const F *code,const F *keys,F *tree,
                                    unsigned a,unsigned b) {
    unsigned base=position(tid(),a,b);
    F s[16];
    #pragma unroll
    for(unsigned i=0;i<16;i++) s[i]=code[base+(__brev(i)>>28)];
    compress(s,LEAF16,keys,tree+4*tid());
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
