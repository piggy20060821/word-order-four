// Check the displayed inequalities from the other direction: enumerate outer sets,
// then maximize the inner sum. The four-order preprint enumerates inner sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <functional>
#ifdef NDEBUG
#error Compile this verifier with assertions enabled.
#endif
#include <set>
#include <string>
#include <vector>
using namespace std;
int run(bool four) {
 vector<string> names={"1234","1324","2134","3124","1243","1342","1423","2314","2341","2143","3214","2431","3241","1432","4132","4123","3142","2413","4213","4312","3412","4231","3421","4321"};
 int order3[]={0,1,5,2,4,3};
 assert(set<string>(names.begin(),names.end()).size()==24);
 for(auto v:names){sort(v.begin(),v.end());assert(v=="1234");}
 assert(set<int>(order3,order3+6).size()==6);
 int n=four?24:6;
 int D[24][24]={}, M[25][25]={};
 for(int u=0;u<n;u++)for(int v=0;v<n;v++) {
 if (four) {
 for (int i=0;i<4;i++)for(int j=i+1;j<4;j++) D[u][v]+=(names[u][i]<names[u][j])!=(names[v][i]<names[v][j]);
 }else{int d=abs(order3[u]-order3[v]);D[u][v]=min(d,6-d);}
 assert((u==v)==(D[u][v]==0));
 }
 // Isometries move any member of B to point 0. Gray-code updates for all scores.
 int score[24]={};for(int u=0;u<n;u++)score[u]=D[u][0];
 for(int u=0;u<n;u++) {
  int sum=0;
  for (int v=0;v<n;v++) {
   sum+=D[u][v];assert(D[u][v]==D[v][u]);
  }
  assert(sum==(four?72:9));
 }
 ofstream table(four?"coefficients24.csv":"coefficients6.csv");
 assert(table); table<<"i,j,M,W,C\n";
 // Maximize mean cost minus diagonal cost on binary weight vectors.
 int cap=0,minK=0;
 const int muNum=four?72:9, muDen=four?23:5;
 int gamma=999;
 int checked=0;unsigned mask=1;
 for(unsigned k=0;k<(1u<<(n-1));k++) {
  if(k) {
   unsigned change=1+__builtin_ctz(k); mask^=1u<<change;
   int mul=((mask>>change)&1)?1:-1;
   for(int u=0;u<n;u++)score[u]+=mul*D[u][change];
  }
  int values[24],j=0;
  for(unsigned b=mask;b;b&=b-1)values[j++]=score[__builtin_ctz(b)];
  int diagonal=0;
  for(int l=0;l<j;l++)diagonal+=values[l];
  int gap=muNum*j*(j-1)-muDen*diagonal;
  if(gap>cap || (gap==cap && j<minK)) {cap=gap;minK=j;}
  sort(values,values+j,greater<int>()); int tot=0;
  for(int i=1;i<=j;i++){tot+=values[i-1];M[i][j]=max(M[i][j],tot);}
 }
 set<pair<int,int>> zeros;
 for(int i=1;i<=n;i++) for(int j=i;j<=n;j++) {
  int w=0;
  for(int a=0;a<i;a++)for(int b=0;b<j;b++)w+=D[a][b];
  int slack=four?360*i*(j-1)-49*M[i][j]-66*w:9*i*(j-1)-2*M[i][j]-3*w;
  table<<i<<','<<j<<','<<M[i][j]<<','<<w<<','<<slack<<'\n';
  if (slack>0) gamma=min(gamma,slack);
  checked++;assert(slack>=0);if(j==n)assert(!slack);
  else if(!slack)zeros.insert({i,j});
 }
 cout<<n<<" vertices, "<<(1u<<(n-1))<<" outer sets, "<<checked<<" inequalities; nonterminal zeros:";
 for(auto p:zeros)cout<<" ("<<p.first<<","<<p.second<<")";
 cout<<endl;
 set<pair<int,int>> expected{{1,1},{1,2},{2,2},{n-2,n-2},{n-2,n-1},{n-1,n-1}};
 assert(zeros==expected);
 assert(gamma==(four?11:1));
 int beta=four?49:2;
 assert(gamma<=beta);
 cout<<"Minimum positive slack = "<<gamma<<", scale = "<<beta<<endl;
 assert(cap==(four?1960:14));assert(minK==(four?12:3));
 cout<<"Maximum drop per squared range = "<<cap<<"/"<<muDen
     <<", smallest attaining size = "<<minK<<endl;
 table.close();assert(table.good());
 return 0;
}
int main(){run(false);run(true);}
