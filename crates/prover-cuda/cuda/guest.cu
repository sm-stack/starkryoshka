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
