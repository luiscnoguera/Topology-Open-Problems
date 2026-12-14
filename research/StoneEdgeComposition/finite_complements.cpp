// Exhaustive finite complement census for chapter 64, Q7 (m1502).
// c++ -O3 -std=c++17 finite_complements.cpp -o finite_complements
// The finite relation space is represented by n*n bits, n<=5.
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
using namespace std;
int main(){
  for(int n=1;n<=5;n++){
    using U=uint32_t;
    const U rowMask=(1u<<n)-1, all=(1u<<(n*n))-1;
    U diag=0;
    vector<int> edges;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
      if(i==j)diag|=1u<<(i*n+j);else edges.push_back(i*n+j);
    }
    auto closure=[&](U r){
      for(int k=0;k<n;k++){
        U row=(r>>(k*n))&rowMask;
        for(int i=0;i<n;i++)if(r&(1u<<(i*n+k)))r|=row<<(i*n);
      }
      return r;
    };
    vector<U> ps;
    for(U s=0;s<(1u<<edges.size());s++){
      U r=diag;
      for(size_t i=0;i<edges.size();i++)if(s&(1u<<i))r|=1u<<edges[i];
      if(closure(r)==r)ps.push_back(r);
    }
    vector<int> counts(ps.size());
    for(size_t i=0;i<ps.size();i++)for(size_t j=i;j<ps.size();j++)
      if((ps[i]&ps[j])==diag&&closure(ps[i]|ps[j])==all){
        counts[i]++;if(i!=j)counts[j]++;
      }
    map<int,int> hist;
    for(int c:counts)hist[c]++;
    cout<<n<<" "<<ps.size()<<" ";
    for(auto [c,h]:hist)cout<<c<<":"<<h<<" ";
    cout<<"\n";
  }
}
