function certificates(){
  // M15 v4, Prop. 15.16. Weighted moments on periodic orbits.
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
    // Collect adjacent z powers after applying orbit_step.
    for(let a=0;a<=3;a++)for(let r=0;r<=j;r++){
      const num=Array(j+2).fill(0n),den=Array(j+2).fill(1n)
      function accum(i,p,q){num[i]=num[i]*q+p*den[i];den[i]*=q}
      const input=row.map(({k,a:u,b:v})=>{
        const m=k+r,t=BigInt(4*m-2*a)
        accum(k-1,u*t+v*(t-1n),t-1n);accum(k,-u*(t+2n),t-1n)
        return `((${u}) * M ${m} + (${v}) * I ${m})`
      })
      const output=num.flatMap((p,i)=>p===0n?[]:[`((${p}) / (${den[i]})) * I ${r+i+1}`])
      const t=`(4 * (b : ℝ) - ${2*a})`
      const subst=s=>s.replaceAll('M ', 'moment o '+(a+1)+' ').replaceAll('I ', 'moment o '+a+' ')
      const step=subst(`have h : ∀ b : ℕ, M b = (${t} * I b - (${t} + 2) * I (b+1)) / (${t} - 1) := by
    intro b
    convert orbit_step o ${a} b using 1 <;> norm_num`)
      add(a,`orbit-x${a}-j${j}-r${r}`,'(o : Orbit)',subst(sum(input)),subst(sum(output)),step+'\n  simp only [h]\n  norm_num <;> ring')
    }
  }
  if(groups.some(g=>Object.keys(g).length!==240)||seen.size!==960)throw Error('coverage')
  return groups
}
const groups=certificates()
const all=Object.assign({},...groups)
const target=process.argv[2]
const ids=target==='sample' ? groups.flatMap(g=>[Object.keys(g)[0],Object.keys(g).at(-23),Object.keys(g).at(-1)]) : target==='all' ? Object.keys(all) : [target]
const fs=require('node:fs')
const prior=fs.readFileSync(require('node:path').join(__dirname,'../../lean/Manuscript15/PeriodicIntegralV4.lean'),'utf8')
const orbit=prior.split('-- independent-proof ')[0].replace('import Manuscript15.PeriodicJetsV4','import Mathlib').replace('open MeasureTheory Manuscript15.PeriodicJetsV4','open MeasureTheory')
if(!orbit.includes('structure Orbit where'))throw Error('Orbit header changed')
const header=orbit+`end Manuscript15.PeriodicIntegralV4
open Manuscript15.PeriodicIntegralV4
namespace Manuscript15.OrbitMomentsV4

def mon (o : Orbit) (a b : ℕ) (s : ℝ) := o.x s ^ a * o.z s ^ b

noncomputable def moment (o : Orbit) (a b : ℕ) : ℝ := ∫ s in (0:ℝ)..o.T, mon o a b s

theorem orbit_step (o : Orbit) (a b : ℕ) :
    moment o (a+1) b = ((4*(b:ℝ)-2*(a:ℝ))*moment o a b -
      (4*(b:ℝ)-2*(a:ℝ)+2)*moment o a (b+1))/(4*(b:ℝ)-2*(a:ℝ)-1) := by
  let d : ℝ := 4*(b:ℝ)-2*(a:ℝ)
  have hn : d-1 ≠ 0 := by
    intro h
    unfold d at h
    have he : 4*(b:ℝ) = 2*(a:ℝ)+1 := by linarith
    have he' : 4*b = 2*a+1 := by exact_mod_cast he
    omega
  have hc (c : ℝ) (i j : ℕ) : Continuous (fun s => c * mon o i j s) := by
    have hx : Continuous o.x := continuous_iff_continuousAt.mpr fun t => (o.dx t).continuousAt
    have hz : Continuous o.z := continuous_iff_continuousAt.mpr fun t => (o.dz t).continuousAt
    unfold mon
    fun_prop
  have c1 := hc (d-1) (a+1) b
  have c2 := hc d a b
  have c3 := hc (d+2) a (b+1)
  have c23 : Continuous (fun s => d*mon o a b s - (d+2)*mon o a (b+1) s) := c2.sub c3
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) o.T, HasDerivAt (fun u => o.H u * mon o a b u)
      ((d-1)*mon o (a+1) b s - (d*mon o a b s - (d+2)*mon o a (b+1) s)) s := by
    intro s _
    have hm : HasDerivAt (fun u => mon o a b u) (-d * o.H s * mon o a b s) s := by
      unfold mon d
      convert ((o.dx s).pow a).mul ((o.dz s).pow b) using 1 <;>
        cases a <;> cases b <;> simp [pow_succ] <;> ring
    have hh : HasDerivAt (fun u => o.H u * mon o a b u)
        ((-o.x s+2*o.z s-d*(1-o.x s-o.z s))*mon o a b s) s := by
      rw [← o.energy s]
      convert (o.dH s).mul hm using 1 <;> ring
    convert hh using 1 <;> simp only [mon, pow_succ] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((c1.sub (c2.sub c3)).intervalIntegrable _ _)
  have hp : o.H o.T * mon o a b o.T = o.H 0 * mon o a b 0 := by simp only [mon,o.px,o.pz,o.ph]
  rw [hp, sub_self, intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c23.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact sub_eq_zero.mp hi
#print axioms orbit_step
`
const source=ids.map(id=>{if(!Object.hasOwn(all,id))throw Error(id);return all[id]})
require('node:fs').writeFileSync('OneM15Proof.lean',[header,...source,'end Manuscript15.OrbitMomentsV4\n'].join('\n'))
