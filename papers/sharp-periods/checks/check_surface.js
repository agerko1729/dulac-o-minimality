// Rank lower bounds for the surface example accompanying Lemma 4.2.
// P0 = 1 - x*x - y*y. Q = 2 + x**8 + y**8.
// Order the blocks (2 div b - c0 - c1, Q condition, P0 condition).
// Use the largest nonzero index as pivot. Results and the matching
// characteristic-zero upper bounds are explained in the review record.
"use strict";
const assert = require("node:assert/strict");
function check(t) {
  const f=n=>(n+1)*(n+2)/2
  const p=10007, inv=a=>{let b=p-2,y=1; while(b){if (b%2) y=y*a%p; b=b>>1; a=a*a%p}return y}
  const g=(d,i)=>f(d-1)+i
  const nD=f(t), nQ=f(t+8), nR=f(t+2), nTot=nD+nQ+nR
  const row=new Int32Array(nTot),cache={}, counts={R:0,Q:0,D:0,add:0}
  function insert(entries,flag){
    let hi=0
    for (const [j,c] of entries.filter(([j,c])=>c)){
      row[j]=(c+p)%p
      hi=Math.max(hi,j)
    }
    while(hi>=0){
      let a=row[hi]; row[hi]=0
      if (a){
        if (cache[hi]){
          let list=cache[hi]
          for(let k=0;k<list.length;k+=2){
            let j=list[k]
            row[j]=(row[j]+(p-a)*list[k+1])%p
          }
        }else{
          let b=inv(a),list=[]
          for(let j=0;j<hi;j++)if(row[j]){
            list.push(j,b*row[j]%p);row[j]=0
          }
          cache[hi]=list
          counts[flag?'add':hi<nD?'D':hi<nD+nQ?'Q':'R']++
          return
        }
      }
      hi--
    }
  }
  for (let x=0;x<2;x++)for(let d=0;d<=t+1;d++)for(let i=0;i<=d;i++)
    insert([[nD+nQ+g(d+1,i+x),-2],[nD+g(d+7,i+7*x),8],[g(d-1,i-x),2*(x?i:d-i)]])
  for(let d=0;d<=t;d++)for(let i=0;i<=d;i++){
    insert([[nD+nQ+g(d,i),-1],[nD+nQ+g(d+2,i+2),1],[nD+nQ+g(d+2,i),1],[g(d,i),-1]])
    insert([[nD+g(d,i),-2],[nD+g(d+8,i+8),-1],[nD+g(d+8,i),-1],[g(d,i),-1]])
  }
  for(let j=0;j<f(Math.min(51,t));j++)insert([[j,1]],true)
  const rankE=counts.R+counts.Q, rankStack=rankE+counts.D
  const quotient=nD-counts.D
  assert.equal(rankE,nQ+nR)
  assert.equal(rankStack,2*f(t+1)+2*f(t)-f(t-8))
  assert.equal(quotient,65)
  assert.equal(counts.add,65)
  console.log("Degree cutoff %d, constraint rank %d, combined rank %d, quotient %d, added %d.",
              t,rankE,rankStack,quotient,counts.add)
}
check(51)
check(101)

