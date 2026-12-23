function project(a,j,r){
  // Independent projection of x^a z^r v_{2j} to pure z moments.
  // Use the pole expansion for the input coefficients, and a descending
  // polynomial recurrence for each mixed monomial. All fractions are exact.
  const bin=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v*4n**BigInt(n-k)*(-9n)**BigInt(k)}
  const gcd=(x,y)=>y===0n?(x<0n?-x:x):gcd(y,x%y)
  const terms=new Map()
  function reduce(i,b,u,v){
    if(!u)return
    if(i===0){
      const [p,q]=terms.get(b)||[0n,1n]
      const m=p*v+q*u,n=q*v,g=gcd(m,n)*(n<0n?-1n:1n)
      terms.set(b,[m/g,n/g]);return
    }
    const d=BigInt(4*b-2*(i-1))
    reduce(i-1,b,u*d,v*(d-1n))
    reduce(i-1,b+1,-u*(d+2n),v*(d-1n))
  }
  for(let k=1;k<=j+1;k++){
    const p=bin(j-1,k-1),q=bin(j-1,k-2),t=972n*BigInt(j-1)
    reduce(a+1,k+r,90n*p-t*bin(j-2,k-2),1n)
    reduce(a,k+r,-144n*p+252n*q+t*(bin(j-2,k-2)-bin(j-2,k-3)),1n)
  }
  return [...terms].sort(([x],[y])=>x-y).filter(([, [m]])=>m!==0n).map(([b,[m,n]])=>`((${m}) / ${n}) * moment o 0 ${b}`).join(' +\n    ')
}

// Reuse the exact Orbit structure and orbit_step from #1273. Include the
// original one-step theorem beside each new theorem and audit both.
const fs=require('node:fs'), path=require('node:path')
const expected=[]
for(let a=1;a<=2;a++)for(let j=8;j<=22;j++)for(let r=0;r<=j;r++)expected.push('pure-z-x'+a+'-j'+j+'-r'+r)
if(new Set(expected).size!==480)throw Error('incomplete grid')
const target=process.argv[2]
const ids=target==='sample'?[0,217,239,240,457,479].map(i=>expected[i]):target==='all'?expected:[target]
if(!ids.every(id=>expected.includes(id)))throw Error('unknown case')
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'orbit-'))
let prior
try {
  require('node:child_process').execFileSync(process.execPath,[path.join(__dirname,'orbit_moments_v4.cjs'),'all'],{cwd:tmp})
  prior=fs.readFileSync(path.join(tmp,'OneM15Proof.lean'),'utf8')
} finally { fs.rmSync(tmp,{recursive:true,force:true}) }
const head=prior.split('theorem m15_orbit_')[0]
if(!head.includes('#print axioms orbit_step'))throw Error('missing recurrence')
const blocks=[head]
for(const id of ids){
  const [a,j,r]=id.match(/\d+/g).map(Number)
  const name='m15_orbit_x'+a+'_j'+j+'_r'+r
  const start=prior.indexOf('theorem '+name+' '),end=prior.indexOf('#print axioms '+name+'\n',start)
  if(start<0||end<start)throw Error(name)
  const step=prior.slice(start,end)
  const lhs=step.split(' =\n')[0]
  if(!lhs.includes('moment o '+(a+1)+' ')||!lhs.includes('moment o '+a+' ')||lhs.includes(':= by'))throw Error('unexpected statement')
  const result=name.replace('m15_orbit','m15_pure_z')
  const proof=['  refine ('+name+' o).trans ?_']
  for(let i=a-1;i>=0;i--){
    const d='(4 * (b : ℝ) - '+(2*i)+')'
    const m='moment o '+i
    proof.push(`  have h${i} : ∀ b : ℕ, moment o ${i+1} b = (${d} * ${m} b - (${d} + 2) * ${m} (b+1)) / (${d} - 1) := by
    intro b
    convert orbit_step o ${i} b using 1 <;> norm_num`)
    proof.push('  simp only [h'+i+']')
  }
  proof.push('  norm_num <;> ring')
  blocks.push(step+'#print axioms '+name,lhs.replace(name,result)+' =\n    '+project(a,j,r)+' := by',...proof,'#print axioms '+result,'')
}
blocks.push('end Manuscript15.OrbitMomentsV4','')
fs.writeFileSync('OneM15Proof.lean',blocks.join('\n'))
