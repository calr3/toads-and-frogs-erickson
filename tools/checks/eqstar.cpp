// Test T^a .^k F^b = {a-b | a-b} (a >= b) via P = .F^(a-b)TTFF T^a .^k F^b, which equals G-(a-b); check P = *.
#include <bits/stdc++.h>
using namespace std; int n; unordered_map<string,char> memo;
bool win(string &s,bool star,int p){ string key=s+(char)('0'+star*2+p); auto it=memo.find(key); if(it!=memo.end()) return it->second;
  bool w=false; if(star && !win(s,false,1-p)) w=true;
  char me=p?'F':'T', op=p?'T':'F'; int d=p?-1:1;
  for(int i=0;i<n&&!w;i++) if(s[i]==me){ int j=i+d; if(j<0||j>=n) continue;
    int k = s[j]=='.'?j:(s[j]==op&&j+d>=0&&j+d<n&&s[j+d]=='.'?j+d:-1); if(k<0) continue;
    swap(s[i],s[k]); if(!win(s,star,1-p)) w=true; swap(s[i],s[k]); }
  memo[key]=w; return w; }
int main(int c,char**v){ int k=atoi(v[1]),lo=atoi(v[2]),hi=atoi(v[3]);
  for(int a=lo;a<=hi;a++) for(int b=lo;b<=a;b++){ string s="."+string(a-b,'F')+"TTFF"+string(a,'T')+string(k,'.')+string(b,'F'); n=s.size(); memo.clear();
    bool L=win(s,true,0), R=win(s,true,1); // P+* = 0 iff neither first player wins
    printf("k=%d a=%d b=%d  %s\n",k,a,b,(!L&&!R)?"= {a-b|a-b}":"FAILS"); fflush(stdout);} }
