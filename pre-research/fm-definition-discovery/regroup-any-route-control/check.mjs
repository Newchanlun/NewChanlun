// Exhaust every rooted unordered hierarchy, not just binary refinements.
// Small finite test domain: all masks <=31. Integer cross products are exact here.
import assert from 'node:assert/strict';
const bits = m => Array.from({length:5},(_,i)=>1<<i).filter(i=>m&i);
function* partitions(m) {
  if (!m) { yield []; return; }
  const first=m&-m;
  for(let b=m;b;b=(b-1)&m) if (b&first)
    for(const rest of partitions(m^b)) yield [b,...rest];
}
function* product(choices, i=0) {
  if(i===choices.length) {yield []; return;}
  for(const t of choices[i]) for(const tail of product(choices,i+1)) yield [t,...tail];
}
const memo=new Map();
function trees(m) {
  if(!memo.has(m)) {
    const out=[];
    if((m&(m-1))===0) out.push({m,subs:[]});
    else for(const part of partitions(m)) if(part.length>1)
      for(const subs of product(part.map(trees))) out.push({m,subs});
    memo.set(m,out);
  }
  return memo.get(m);
}
function examine(ends,mass) {
  const S=(1<<ends.length)-1, caps=[0], vals=[0];
  for(let m=1;m<=S;m++) {
    const a=m&-m, i=Math.log2(a);
    caps[m]=caps[m^a]+mass[i]; vals[m]=vals[m^a]+mass[i]*ends[i];
  }
  const cmp=(a,b)=>vals[a]*caps[b]-vals[b]*caps[a];
  function wins(t,strict) {
    if(!t.subs.length) return t.m;
    return t.subs.reduce((acc,u)=>acc|((strict?cmp(u.m,t.m)>0:cmp(u.m,t.m)>=0)?wins(u,strict):0),0);
  }
  let witness=null;
  for(let a=1;a<=S;a++) for(let b=a+1;b<=S;b++)
    if(!(a&b) && cmp(a,b)===0 && cmp(a,S)>=0) witness??=[bits(a),bits(b)];
  const all=trees(S), masks=all.map(t=>wins(t,true));
  assert.equal(masks.includes(0),witness!==null);
  assert.ok(all.every(t=>wins(t,false)!==0));
  return {nTrees:all.length, blindCount:masks.filter(x=>!x).length,
          common:bits(masks.reduce((a,b)=>a&b,S)), union:bits(masks.reduce((a,b)=>a|b,0)),witness};
}
let cases=0, readings=0;
for(let n=1;n<=5;n++) {
  const expectedTrees=[1,1,4,26,236][n-1];
  for(let k=0;k<3**n;k++) {
    const vals=Array.from({length:n},(_,i)=>1+Math.floor(k/3**i)%3);
    const weights=[Array(n).fill(1)]; if(n>1) weights.push(vals.map((_,i)=>i+1));
    for(const w of weights) {let x=examine(vals,w);assert.equal(x.nTrees,expectedTrees);cases++;readings+=x.nTrees;}
  }
}
console.log({cases,readings,assertions:'strict empty-set iff tie at/above root; weak winners nonempty'});
for(const vals of [[6,5,1],[3,5,7,2]]) {
  console.log({vals,leafIds:'1=A 2=B 4=C 8=D',...examine(vals,Array(vals.length).fill(1))});
}
