// TASA Appendix Z: memory-bounded 64-bit high-address benchmark (C++17).
// No full primorial, no external prime table; independent deterministic audit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using u64=std::uint64_t;
using u128=__uint128_t;

u64 powmod(u64 a,u64 d,u64 n){
    u64 r=1;
    for(;d;d>>=1,a=(u128)a*a%n) if(d&1) r=(u128)r*a%n;
    return r;
}
bool prime64(u64 n){
    if(n<2) return false;
    for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37})
        if(n%p==0) return n==p;
    u64 d=n-1; int s=0;
    while(!(d&1)){d>>=1;++s;}
    for(u64 a:std::array<u64,7>{2,325,9375,28178,450775,9780504,1795265022}){
        if(a%n==0) continue;
        u64 x=powmod(a%n,d,n);
        if(x==1||x==n-1) continue;
        bool pass=false;
        for(int i=1;i<s;++i){x=(u128)x*x%n;if(x==n-1){pass=true;break;}}
        if(!pass) return false;
    }
    return true;
}
u64 isqrt64(u64 n){
    u64 lo=0,hi=1ULL<<32;
    while(hi-lo>1){u64 m=lo+(hi-lo)/2;if((u128)m*m<=n)lo=m;else hi=m;}
    return lo;
}
std::vector<u64> basePrimes(u64 n){
    std::vector<std::uint8_t> b(n+1,1); b[0]=0;if(n>0)b[1]=0;
    std::vector<u64> ps;
    for(u64 p=2;p<=n;++p)if(b[p]){
        ps.push_back(p);
        if(p<=n/p)for(u64 q=p*p;q<=n;q+=p)b[q]=0;
    }
    return ps;
}
int main(int argc,char** argv){
    const u64 A=argc>1?std::stoull(argv[1]):1000000000000000000ULL;
    const u64 W=argc>2?std::stoull(argv[2]):1000000;
    if(!W || A>UINT64_MAX-W)throw std::runtime_error("Invalid interval");
    const u64 cutoff=argc>3?std::stoull(argv[3]):isqrt64(A+W-1);
    if(A<=cutoff||cutoff<2)throw std::runtime_error("Require A>cutoff>=2");
    std::vector<std::uint8_t> b(W,1);
    auto base=basePrimes(isqrt64(cutoff));
    u64 layers=0,last=0; long double density=1;
    auto activate=[&](u64 p){
        ++layers;last=p;density*=1-1.0L/p;
        for(u64 i=(p-A%p)%p;i<W;i+=p)b[i]=0;
    };
    activate(2);
    constexpr u64 BLOCK=1<<20;
    for(u64 lo=3;lo<=cutoff;){
        u64 len=std::min(BLOCK,(cutoff-lo)/2+1),hi=lo+2*(len-1);
        std::vector<std::uint8_t> segment(len,1);
        for(u64 p:base){
            if(p==2)continue;
            if(p>hi/p)break;
            u64 q=std::max(p*p,lo+(p-lo%p)%p);
            if(!(q&1))q+=p;
            for(;q<=hi;q+=2*p)segment[(q-lo)/2]=0;
        }
        for(u64 i=0;i<len;++i)if(segment[i])activate(lo+2*i);
        lo=hi+2;
    }
    u64 count=0,ref=0,fp=0,fn=0;
    for(u64 i=0;i<W;++i){bool p=prime64(A+i);count+=b[i];ref+=p;fp+=b[i]&&!p;fn+=!b[i]&&p;}
    u64 next=last+1;while(!prime64(next))++next;
    bool guaranteed=(u128)(A+W-1)<(u128)next*next;
    std::cout<<std::setprecision(14)
       <<"{\"start\":"<<A<<",\"addresses\":"<<W<<",\"cutoff\":"<<cutoff
       <<",\"layers\":"<<layers<<",\"last_generator\":"<<last<<",\"next_generator\":"<<next
       <<",\"candidates\":"<<count<<",\"reference_primes\":"<<ref<<",\"false_positives\":"<<fp
       <<",\"false_negatives\":"<<fn<<",\"exact_guarantee\":"<<(guaranteed?"true":"false")
       <<",\"candidate_density\":"<<(long double)count/W<<",\"reference_density\":"<<(long double)ref/W
       <<",\"global_density_approx\":"<<density<<"}\n";
    return guaranteed&&(fp||fn)?1:0;
}
