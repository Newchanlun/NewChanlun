from pathlib import Path as P
s=P('scripts/model.cpp.txt').read_text().split('long long denom')[0]
s+='''
long bad[2]={},rewrite[2]={},den=0;
Rows closed(Rows s){s.erase(remove_if(s.begin(),s.end(),[](auto r){return !r[2];}),s.end());return s;}
void test(V &v,array<Rows,2> prev){
 int n=v.size()-1;
 if(n){den++;
 for(int k=0;k<2;k++){auto rs=run(v,k?LAND^BOUND:LAND);
 for(auto [a,b,z]:rs) if(b-a<3||(b-a)%2==0||!overlap(v,a)||((v[a]<v[b])!=(v[a]<v[a+1]))||v[a]==v[b])bad[k]++;
 auto cl=closed(rs);if(cl.size()<prev[k].size()||!equal(prev[k].begin(),prev[k].end(),cl.begin()))rewrite[k]++;prev[k]=cl;}}
 if(n==9)return;
 for(int y=0;y<=5;y++)if(y!=v.back()&&(n==0||((y>v.back())!=(v.back()>v[v.size()-2])))){v.push_back(y);test(v,prev);v.pop_back();}
}
int main(){for(int i=0;i<=5;i++){V v{i};test(v,{});}cout<<den<<" "<<bad[0]<<" "<<bad[1]<<" "<<rewrite[0]<<" "<<rewrite[1]<<"\\n";}
'''
P('build/bounds.cpp').write_text(s)
