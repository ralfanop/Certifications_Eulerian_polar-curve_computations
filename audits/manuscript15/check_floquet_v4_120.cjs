// M15 v4 (15.tex, SHA-256 8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05).
// From repository root run node audits/manuscript15/check_floquet_v4_120.cjs.
// Compare exact coefficients with Eqs. 1492-1502 and check that the compiled
// Lean identities are exactly those generated from the recurrence.
// This finite algebra check does not establish the analytic asymptotic bound.
'use strict'
const fs = require('node:fs')
const G = [
  ["-15/2"],
  ["-12","63/8"],
  ["-48","1251/14","-5265/112"],
  ["-192","2988/7","-58941/308","-86103/1408"],
  ["-768","11790/7","-1053/77","-260631/176","136647/256"],
  ["-3072","190926/35","3205656/385","-849278277/40040","66246417/4940","-5496074613/1770496"],
  ["-12288","418158/35","35260488/385","-3947314923/20020","561180215043/3695120","-109048820902821/1903725824","103556582325/8808448"],
  ["-49152","-373266/35","268933284/385","-4086735957/2860","1126378241091/923780","-49289064212871/67990208","1145296383417/2202112","-7857738477/32768"],
  ["-196608","-12331026/35","156361104/35","-174717270459/20020","7620781924341/923780","-697830746013711/67990208","51280125427386/2860165","-776304767028447/42219520","1478566157293179/193003520"],
  ["-786432","-103292946/35","9828312444/385","-942562038699/20020","56356040722851/923780","-91806873429270177/475931456","20871597271679829/38630800","-1923279978334722072201/2222661708800","148403828377562311394001/195594230374400","-47215471353048375651/163484794880"]
]
const U = ["5/2","25/8","125/16","3125/128","21875/256","328125/1024","2578125/2048","167578125/32768","1396484375/65536","23740234375/262144"]

function build120(G,U){
  const jobs = new Map()
  function proof(id,note,args,goal,tactic='ring') {
    if(jobs.has(id)) throw Error(id)
    const name='m15_'+id.replaceAll('-','_')
    jobs.set(id,`import Mathlib.Tactic.Ring\nimport Mathlib.Data.Real.Basic\n\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 12000\nnamespace Manuscript15.FloquetV4\n\n-- ${note}\ntheorem ${name} ${args} :\n    ${goal} := by\n  ${tactic}\n\n#print axioms Manuscript15.FloquetV4.${name}\nend Manuscript15.FloquetV4\n`)
  }
  function gcd(a,b){return b===0n?(a<0n?-a:a):gcd(b,a%b)}
  function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('division by zero');const k=gcd(n,d)*(d<0n?-1n:1n);return [n/k,d/k]}
  const add=([a,b],[c,d])=>Q(a*d+b*c,b*d)
  const mul=([a,b],[c,d])=>Q(a*c,b*d)
  const show=([a,b])=>b===1n?String(a):`${a}/${b}`
  const read=s=>Q(...s.split('/'))
  const check=(v,target,where)=>{if(show(v)!==target)throw Error(`${where}: ${show(v)} vs ${target}`)}
  // Represent x^a z^b by a pair of exponents. Even p indices carry an implicit H.
  function poly(...terms){
    const m=new Map()
    for(const [a,b,c] of terms){const k=a+','+b;m.set(k,add(m.get(k)||Q(0),Array.isArray(c)?c:Q(c)))}
    return [...m].filter(([,c])=>c[0]!==0n).map(([k,c])=>[...k.split(',').map(Number),c])
  }
  const scale=(p,c)=>p.map(([a,b,v])=>[a,b,mul(v,c)])
  const prod=(p,r)=>poly(...p.flatMap(([a,b,v])=>r.map(([i,j,w])=>[a+i,b+j,mul(v,w)])))
  const showP=p=>p.map(([a,b,v])=>`(${show(v)})`+(a?`*x^${a}`:'')+(b?`*z^${b}`:'')).join(' + ')||'0'
  const H2=poly([0,0,1],[1,0,-1],[0,1,-1]), Hp=poly([1,0,-1],[0,1,2])
  const A=poly([1,1,90],[0,2,252],[0,1,-144]), B=prod(poly([0,2,972]),H2), q=poly([0,0,4],[0,1,-9])
  const V=[poly([0,1,-15]),[],A], P=[[]]
  let power=poly([0,0,1])
  for(let j=2;j<=9;j++){
    V[2*j]=prod(power,poly(...prod(A,q),...scale(B,Q(j-1))))
    power=prod(power,q)
  }
  for(let k=1;k<=20;k++){
    const r=k-1, v=V[r]||[], prev=P[r]
    const euler=poly(...prev.map(([a,b,c])=>[a,b,mul(c,Q(2*a-4*b))]))
    const derivative=r%2?euler:poly(...prod(Hp,prev),...prod(H2,euler))
    const d=r%2?showP(euler):`(-x+2*z)*(${showP(prev)})+(1-x-z)*(${showP(euler)})`
    let sum=[],products=[]
    for(let i=1;i<=r/2;i++){
      const j=r-i, factor=i===j?1:2, bothEven=i%2===0&&j%2===0
      const p=prod(P[i],P[j])
      sum=poly(...sum,...scale(bothEven?prod(H2,p):p,Q(factor)))
      products.push(`${factor}*${bothEven?'(1-x-z)*':''}(${showP(P[i])})*(${showP(P[j])})`)
    }
    P[k]=scale(poly(...v,...scale(derivative,Q(-1)),...scale(sum,Q(-1))),Q(1,2))
    proof(`riccati-p${k}`,`Eqs. 1480-1481. Coefficient of n^(-${r})${k%2?'':', after factoring out H'}. D monomials use (2a-4b)H.`, '(x z : ℝ)',`2*(${showP(P[k])}) +\n      (${d}) +\n      (${products.join(' +\n       ')||'0'}) =\n      ${showP(v)}`)
  }
  const cache=new Map()
  function weight(a,b,k){
    if(!a)return Q(b===k?1:0)
    const key=`${a},${b},${k}`
    if(!cache.has(key)){
      const t=2*a-2-4*b
      cache.set(key,add(mul(Q(t,t+1),weight(a-1,b,k)),mul(Q(2-t,t+1),weight(a-1,b+1,k))))
    }
    return cache.get(key)
  }
  const indices=Array.from({length:10},(_,i)=>i+1)
  function row(a,b){return indices.map(k=>[k,weight(a,b,k)]).filter(([,w])=>w[0]).map(([k,w])=>`(${show(w)})*I ${k}`).join(' + ')||'0'}
  for(let s=6;s<=10;s++)for(let a=1;a<s;a++){
    const b=s-a,t=2*a-2-4*b
    proof(`mixed-x${a}-z${b}`,'Eq. 1482. One elimination step with the two lower rows evaluated in the moment basis.', '(I : ℕ → ℝ)',`(${t+1})*(${row(a,b)}) =\n      (${t})*(${row(a-1,b)}) + (${2-t})*(${row(a-1,b+1)})`)
  }
  for(const j of indices){
    const r=2*j-1, targets=G[j-1]
    if(P[r].some(([a,b])=>a+b>j||b<1))throw Error('moment support')
    for(let k=1;k<=j;k++){
      const terms=P[r].map(([a,b,c])=>[a,b,c,weight(a,b,k)]).filter(t=>t[3][0])
      const value=terms.reduce((s,[,,c,w])=>add(s,mul(c,w)),Q(0))
      check(value,targets[k-1],`c${r}, I${k}`)
      const expr=terms.map(([a,b,c,w])=>`(${show(c)})*(${show(w)}) /- x^${a} z^${b} -/`).join(' +\n      ')
      proof(`floquet-c${r}-i${k}`,`Eq. ${1491+j}. Project p${r} onto I${k} using Eq. 1482.`, '',`(${expr} : ℝ) = (${targets[k-1]})`)
    }
    const value=targets.reduce((s,c,i)=>add(s,mul(read(c),Q(1,3n**BigInt(i+1)))),Q(0))
    check(value,'-'+U[j-1],`static c${r}`)
    proof(`static-c${r}`,'Eq. 1506. Specialize the printed moment expansion to the static circle.', '(T : ℝ)',targets.map((c,i)=>`(${c})*(T/3^${i+1})`).join(' +\n      ')+` = -(${U[j-1]})*T`)
  }
  if(jobs.size!==120)throw Error('incomplete inventory')
  return jobs
}

function render120(jobs){const ns='Manuscript15.FloquetV4';let start=[...jobs.values()][0].split('namespace '+ns)[0];return start+'namespace '+ns+'\n\n'+[...jobs].map(([id,s])=>'-- independent-proof '+id+'\n'+s.split('namespace '+ns+'\n\n')[1].split('end '+ns)[0]+'-- end-independent-proof\n').join('\n')+'\nend '+ns+'\n'}

const jobs = build120(G,U)
const source = render120(jobs)
const target = 'lean/Manuscript15/FloquetCoefficientsV4.lean'
if (process.argv[2] === '--stdout') process.stdout.write(source)
else {
  if (fs.readFileSync(target,'utf8').trimEnd() !== source.trimEnd()) throw Error('Lean source differs from recurrence')
  console.log('120 isolated statements matched. 55 moment coefficients and 10 static specializations agree exactly.')
}
