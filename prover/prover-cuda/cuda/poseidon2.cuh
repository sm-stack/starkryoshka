#pragma once
#include "gl64.cuh"

// Uploaded once from starkryoshka_field::poseidon2_keys::KEYS_16.
DEVICE F seventh(F a) {
    F b=limb_mul(a,a);
    return limb_mul(limb_mul(b,b),limb_mul(b,a));
}
DEVICE void external_layer(F *s) {
    #pragma unroll
    for(int i=0;i<16;i+=4) {
        F a=s[i], b=s[i+1], c=s[i+2], d=s[i+3];
        F ab=add(a,b), cd=add(c,d), t=add(ab,cd);
        s[i]=add(t,add(b,ab));
        s[i+1]=add(t,add(b,add(c,c)));
        s[i+2]=add(t,add(d,cd));
        s[i+3]=add(t,add(d,add(a,a)));
    }
    #pragma unroll
    for(int i=0;i<4;i++) {
        F t=add(add(s[i],s[i+4]),add(s[i+8],s[i+12]));
        #pragma unroll
        for(int j=0;j<16;j+=4) s[i+j]=add(s[i+j],t);
    }
}
template<int K> DEVICE F div2k(F x) {
    // p = 1 mod 2^K, so subtract the low K bits times p first.
    F r=x & ((1ULL<<K)-1);
    return sub(x>>K, r*(P>>K));
}
DEVICE F twice(F a) { return add(a,a); }
DEVICE void internal_layer(F *x) {
    F t=0;
    #pragma unroll
    for(int i=0;i<16;i++) t=add(t,x[i]);
    x[0]=sub(t,twice(x[0]));
    x[1]=add(t,x[1]);
    x[2]=add(t,twice(x[2]));
    x[3]=add(t,div2k<1>(x[3]));
    x[4]=add(t,add(x[4],twice(x[4])));
    x[5]=add(t,twice(twice(x[5])));
    x[6]=sub(t,div2k<1>(x[6]));
    x[7]=sub(t,add(x[7],twice(x[7])));
    x[8]=sub(t,twice(twice(x[8])));
    x[9]=add(t,div2k<3>(x[9]));
    x[10]=add(t,div2k<4>(x[10]));
    x[11]=add(t,div2k<5>(x[11]));
    x[12]=sub(t,div2k<3>(x[12]));
    x[13]=sub(t,div2k<4>(x[13]));
    x[14]=sub(t,div2k<5>(x[14]));
    x[15]=add(t,div2k<32>(x[15]));
}
DEVICE void full_rounds(F *s, const F *keys) {
    #pragma unroll 1
    for(int r=0;r<4;r++) {
        // Rotate four lanes at a time so only four independent S-box
        // chains are live. After four iterations lane order is restored.
        #pragma unroll 1
        for(int j=0;j<16;j+=4) {
            F t[4];
            #pragma unroll
            for(int i=0;i<4;i++) t[i]=seventh(add(s[i],keys[16*r+j+i]));
            #pragma unroll
            for(int i=0;i<12;i++) s[i]=s[i+4];
            #pragma unroll
            for(int i=0;i<4;i++) s[i+12]=t[i];
        }
        external_layer(s);
    }
}
DEVICE void poseidon(F *s, const F *keys) {
    external_layer(s);
    full_rounds(s,keys);
    #pragma unroll 1
    for(int i=0;i<22;i++) {
        s[0]=seventh(add(s[0],keys[64+i]));
        internal_layer(s);
    }
    full_rounds(s,keys+86);
}
constexpr F LEAF16=0x4c45414600000002ULL, NODE=0x4e4f444500000001ULL;
DEVICE void compress(F *s, F tag, const F *keys, F *digest) {
    F head[4]={s[0],s[1],s[2],s[3]};
    s[15]=add(s[15],tag);
    poseidon(s,keys);
    #pragma unroll
    for(int j=0;j<4;j++) digest[j]=add(s[j],head[j]);
}
