from pathlib import Path
s=Path('shorten.c.txt').read_text()
start=s.index(' for(int j=0;j<atoi')
s=s[:start]+'''
 int iters=atoi(argv[1]);B cur[2][M];int len[2],tt[2];
 for(int it=0;it<iters;it++){int m=it%2;
 if(it%4096<2){len[m]=lens[m];tt[m]=brev[m];for(int i=0;i<len[m];i++)cur[m][i]=exs[m][i];}
 int n=len[m],tie=tt[m];B x[M];for(int i=0;i<n;i++)x[i]=cur[m][i];
 int edits=1+rnd(3);
 for(int e=0;e<edits;e++){int i=rnd(n);switch(rnd(10)){
 case 0:case 1:if(n>5){for(int j=i;j<n-1;j++)x[j]=x[j+1];n--;}break;
 case 2:if(n<lens[m]+3){for(int j=n;j>i;j--)x[j]=x[j-1];n++;}break;
 case 3:x[i].la=rnd(11)*4;break;case 4:x[i].ha=rnd(11)*4;break;
 case 5:x[i].la=x[i].ha=rnd(9)*4;break;case 6:tie=1-tie;break;
 default:x[i].l=x[i].h=5*rnd(8);break;}}
 if(artificial(x,n,m,tie)){len[m]=n;tt[m]=tie;for(int i=0;i<n;i++)cur[m][i]=x[i];save(x,n,m,tie);}
 }return 0;}'''
Path('build/shorter.c').write_text(s)
