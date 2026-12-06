from pathlib import Path
s=Path('sensitivity.cpp').read_text().split('struct Sum')[0]
s+='''int main(){for(int t=0;t<4;t++){std::mt19937_64 rng(2026120612ULL+t*0x9e3779b97f4a7c15ULL);auto un=[&](int a,int b){return std::uniform_int_distribution<int>(a,b)(rng);};for(int k=0;k<5000;k++){int dir=(rng()&1)?1:-1;Stage st{};st.n=60;std::vector<int>ps={500};for(int i=0;i<60;i++){int16_t a=ps.back(),b=a+(dir==1?un(1,12):-un(1,7));st.raw[i]=i;st.raw[i+1]=i+1;st.realStart[i]=a;st.realEnd[i]=b;st.items[i]={(int16_t)dir,std::min(a,b),std::max(a,b)};ps.push_back(b);dir=-dir;}auto v=go(st,2,true,0);if(v.rows>=2){for(auto p:ps)std::cout<<p<<" ";std::cout<<"\\n";return 0;}}}return 1;}'''
Path('tmp_work/g2w.cpp').write_text(s.replace('"tmp_work/engine.inc"', '"engine.inc"'))
