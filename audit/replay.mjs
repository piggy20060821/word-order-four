const V = [];
function gen(s, left) {
  if (!left.length) V.push(s);
  for (const x of left) gen(s+x, left.filter(y=>y!==x));
}
gen("", [1,2,3,4]);
const D = V.map(p=>V.map(q=>{
  let n=0;
  for(let x=0;x<4;x++) for(let y=x+1;y<4;y++)
    n+=Number((p[x]<p[y])!==(q[x]<q[y]));
  return n;
}));
const P = "1234 1324 2134 3124 1243 1342 1423 2314 2341 2143 3214 2431 3241 1432 4132 4123 3142 2413 4213 4312 3412 4231 3421 4321".split(" ").map(p=>V.indexOf(p));
const M = Array.from({length:25},()=>Array(25).fill(0));
const S = [...D[0]];
let sets=0, extensions=0;
function visit(next, mask, i, H) {
  sets++;
  const outside=[];
  for(let k=1;k<24;k++) if(!(mask & (1<<k))) outside.push(S[k]);
  outside.sort((a,b)=>b-a);
  let cost=H;
  for(let j=i;j<=24-i;j++){
    if(j>i) cost+=outside[j-i-1];
    M[i][j]=Math.max(M[i][j],cost);
    extensions++;
  }
  if(i===12) return;
  for(let k=next;k<24;k++){
    const H2=H+2*S[k];
    for(let v=0;v<24;v++) S[v]+=D[k][v];
    visit(k+1,mask | (1<<k),i+1,H2);
    for(let v=0;v<24;v++) S[v]-=D[k][v];
  }
}
visit(1,1,1,0);
const zero=[]; const rows=[];
for(let i=1;i<=24;i++) for(let j=i;j<=24;j++){
  const m=i+j<=24 ? M[i][j] : 72*(i+j-24)+M[24-j][24-i];
  let w=0;
  for(let a=0;a<i;a++) for(let b=0;b<j;b++) w+=D[P[a]][P[b]];
  const c=360*i*(j-1)-49*m-66*w;
  rows.push([i,j,m,w,c]);
  if(c<0) throw Error([i,j,c]);
  if(c===0 && j<24) zero.push([i,j]);
}
console.log({sets,extensions,zero});

console.log('i,j,M,W,C');for(const row of rows)console.log(row.join(','));
