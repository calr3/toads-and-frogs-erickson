// Is L1 = T^(a-1) . T .^(b-1) F^a  <= 0 (Left to move loses, normal play)?  If so, start(a,b) is infinitesimal.
#include <bits/stdc++.h>
using namespace std; int n; unordered_map<string,char> memo[2];
// win(s, p): player p (0=Left/toads move right, 1=Right/frogs move left) to move wins
bool win(string &s,int p){ auto it=memo[p].find(s); if(it!=memo[p].end()) return it->second;
  bool w=false; char me=p?'F':'T', op=p?'T':'F'; int d=p?-1:1;
  for(int i=0;i<n&&!w;i++) if(s[i]==me){ int j=i+d;
    if(j>=0&&j<n&&s[j]=='.'){ swap(s[i],s[j]); if(!win(s,1-p)) w=true; swap(s[i],s[j]); }
    else if(j>=0&&j<n&&s[j]==op){ int k=j+d; if(k>=0&&k<n&&s[k]=='.'){ swap(s[i],s[k]); if(!win(s,1-p)) w=true; swap(s[i],s[k]); } } }
  memo[p][s]=w; return w; }
int main(int c,char**v){ int a=atoi(v[1]),bmax=atoi(v[2]);
  for(int b=1;b<=bmax;b++){ string s=string(a-1,'T')+"."+"T"+string(b-1,'.')+string(a,'F'); n=s.size();
    memo[0].clear(); memo[1].clear(); bool lw=win(s,0);
    printf("a=%d b=%d  %s  first-move<=0: %s  (states %zu)\n",a,b,s.c_str(),lw?"no":"YES",memo[0].size()+memo[1].size()); fflush(stdout);} }
