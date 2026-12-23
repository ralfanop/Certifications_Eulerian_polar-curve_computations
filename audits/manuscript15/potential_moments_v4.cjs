function certificates(){
  // M15 v4, Prop. 15.16. Compare [u^k] v_{2j}(x,z+u) using the
  // expanded coefficients and the two poles independently. Exact integers only.
  const choose=(n,r)=>{if(r<0||r>n)return 0n;let v=1n;for(let i=1;i<=r;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
  const C=(n,r)=>choose(n,r)*4n**BigInt(Math.max(0,n-r))*(-9n)**BigInt(Math.max(0,r))
  const groups=[{},{},{},{}], seen=new Set()
  function add(g,id,args,lhs,rhs,proof){
    const name='m15_'+id.replaceAll('-','_'), goal=`${args} :\n    ${lhs} =\n    ${rhs}`
    if(seen.has(goal))throw Error(id)
    seen.add(goal)
    groups[g][id]=`theorem ${name} ${goal} := by\n  ${proof}\n#print axioms ${name}\n`
  }
  const sum=xs=>xs.join(' +\n    ')
  for(let j=8;j<=22;j++){
    const row=Array.from({length:j+1},(_,i)=>{
      const k=i+1,p=C(j-1,k-1),q=C(j-1,k-2)
      const a=18n*BigInt(6*k-1)*p,b=36n*BigInt(3*k+1)*(q-p)
      const d=972n*BigInt(j-1)
      if(a!==90n*p-d*C(j-2,k-2)||b!==-144n*p+252n*q+d*(C(j-2,k-2)-C(j-2,k-3)))throw Error('coefficient mismatch')
      return {k,a,b}
    })
    for(let k=1;k<=j+1;k++){
      const shifted=row.slice(k-1).map(({k:m,a,b})=>`((${a}) * x + (${b})) * ${choose(m,k)} * z ^ ${m-k}`)
      function pole(n,terms){return terms.flatMap((term,i)=>{
        const r=k-i
        return r<0||r>n?[]:[`(${term}) * (${choose(n,r)*(-9n)**BigInt(r)}) * (4 - 9*z) ^ ${n-r}`]
      })}
      const simple=pole(j-1,['(90*x-144)*z+252*z^2','90*x-144+504*z','252'])
      const double=pole(j-2,['(1-x-z)*z^2','2*z*(1-x)-3*z^2','1-x-3*z','-1'])
      add(0,`shift-j${j}-k${k}`,'(x z : ℝ)',sum(shifted),sum(simple)+` + ${j-1} * 972 * (${sum(double)})`,'ring')
    }
    // I_b = integral x^a z^b, M_b = integral x^(a+1) z^b.
    // Apply the solved periodic mixed relation at b >= 1 only. These are
    // conditional one-step reductions of the full weighted coefficient.
    for(let a=0;a<=2;a++)for(let r=0;r<=j;r++){
      const num=Array(j+2).fill(0n),den=Array(j+2).fill(1n)
      function accum(i,p,q){num[i]=num[i]*q+p*den[i];den[i]*=q}
      const input=row.map(({k,a:u,b:v})=>{
        const m=k+r,t=BigInt(4*m-2*a)
        accum(k-1,u*t+v*(t-1n),t-1n);accum(k,-u*(t+2n),t-1n)
        return `((${u}) * M ${m} + (${v}) * I ${m})`
      })
      const output=num.flatMap((p,i)=>p===0n?[]:[`((${p}) / ${den[i]}) * I ${r+i+1}`])
      const t=`(4 * (b : ℝ) - ${2*a})`
      const args=`(M I : ℕ → ℝ)\n    (h : ∀ b : ℕ, M b = (${t} * I b - (${t} + 2) * I (b+1)) / (${t} - 1))`
      add(a+1,`moment-x${a}-j${j}-r${r}`,args,sum(input),sum(output),'simp only [h]\n  norm_num <;> ring')
    }
  }
  if(groups.some(g=>Object.keys(g).length!==240)||seen.size!==960)throw Error('coverage')
  return groups
}
const groups=certificates()
const all=Object.assign({},...groups)
const target=process.argv[2]
const ids=target==='sample' ? groups.flatMap(g=>[Object.keys(g)[0],Object.keys(g).at(-23),Object.keys(g).at(-1)]) : target==='all' ? Object.keys(all) : [target]
const header='import Mathlib\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 12000\nnamespace Manuscript15.PotentialMomentsV4\n'
const source=ids.map(id=>{if(!Object.hasOwn(all,id))throw Error(id);return all[id]})
require('node:fs').writeFileSync('OneM15Proof.lean',[header,...source,'end Manuscript15.PotentialMomentsV4\n'].join('\n'))
