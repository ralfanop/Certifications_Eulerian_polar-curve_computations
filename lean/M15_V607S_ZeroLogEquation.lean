import M15_V607S_BackwardLogTransport
import M15_V607L_ZeroTailApprox
import M15_V607R_ActualPhaseJet

/-! The actual zero-energy central parity frame satisfies an exact
backward equation in the additive logarithmic distance. Every matrix
entry has a positive integral radial degree. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.CentralODE M15.Jost522.Fredholm

def logRadialPower (ell s : ℝ) (p : ℕ) : ℂ :=
  (Real.exp (-(ell+s-1)):ℂ)^p

theorem logRadialPower_factor (ell s v : ℝ) (p m : ℕ) :
    logRadialPower ell v p*logRadialPower ell v m=
      logRadialPower ell s (p+m)*(Real.exp ((p+m:ℕ)*(s-v)):ℂ) := by
  unfold logRadialPower
  rw [← pow_add,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  push_cast
  ring

theorem logRadialPower_factor_single (ell s v : ℝ) (p : ℕ) :
    logRadialPower ell v p=logRadialPower ell s p*(Real.exp ((p:ℝ)*(s-v)):ℂ) := by
  simpa only [logRadialPower, pow_zero,mul_one,Nat.add_zero] using logRadialPower_factor ell s v p 0

theorem logRadialPower_norm (ell s : ℝ) (p : ℕ) :
    ‖logRadialPower ell s p‖=(Real.exp (-(ell+s-1)))^p := by
  rw [logRadialPower,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem logRadialPower_norm_le_one {ell s : ℝ} (he : 0≤ell) (hs : 1≤s) (p : ℕ) :
    ‖logRadialPower ell s p‖≤1 := by
  rw [logRadialPower_norm]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))

theorem logRadial_integral {f : ℝ→ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : 0≤C)
    (hb : ∀ v≥1, ‖f v‖≤C) (ell : ℝ) {s : ℝ} (hs : 1≤s) {p : ℕ} (hp : 0<p) :
    IntegrableOn (fun v => logRadialPower ell v p*f v) (Ioi s) ∧
      (∫ v in Ioi s,logRadialPower ell v p*f v)=
        logRadialPower ell s p*backwardLaplace p f s := by
  have hi := (backwardLaplace_integrable_bound (show 1≤(p:ℝ) by exact_mod_cast hp) hC hf hb hs).1
  have he : (fun v => logRadialPower ell v p*f v)=
      fun v => logRadialPower ell s p*((Real.exp ((p:ℝ)*(s-v)):ℂ)*f v) := by
    funext v
    rw [logRadialPower_factor_single ell s v p,mul_assoc]
  rw [he]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,backwardLaplace_eq]⟩

end M15.Normalized.ComplexGeometry
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def centralLogPotential (ell s : ℝ) : ℂ :=
  (Real.exp (ell+s-1):ℂ)^4*g.spatialPotential c (Real.exp (ell+s-1))

def centralLogFrame (v : State) (ell s : ℝ) : State :=
  g.innerFrame c v 0 (Real.exp (ell+s-1))

theorem centralLogPotential_cont (ell : ℝ) : Continuous (g.centralLogPotential c ell) := by
  have h : Continuous (fun s : ℝ => Real.exp (ell+s-1)) := by fun_prop
  exact ((Complex.continuous_ofReal.comp h).pow 4).mul ((g.spatialPotential_continuous c).comp h)

theorem centralLogPotential_bound :
    ∃ M : ℝ, 0≤M ∧ ∀ ell s : ℝ, ‖g.centralLogPotential c ell s‖≤M := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  refine ⟨M,hM,fun ell s => ?_⟩
  let t := Real.exp (ell+s-1)
  have ht : 0<t := Real.exp_pos _
  unfold centralLogPotential
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have H := hV t
  change ‖g.spatialPotential c t‖≤M/(1+|t|)^4 at H
  rw [abs_of_pos ht] at H
  refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
  calc
    _ ≤ (1+t)^4*(M/(1+t)^4) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le (by linarith) 4) (by positivity)
    _ = _ := by field_simp

theorem centralLogPotential_jet :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (g.centralLogPotential c) Q := by
  obtain ⟨Q,hQ,h⟩ := additive_relativeSource_jet g.hk g.hn c (phase_zero k n)
  refine ⟨Q,hQ,fun N => (h N).congrOn ?_⟩
  obtain ⟨T,hT,hr⟩ := strip_regular_right_estimates g.hk g.hn 0
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have hUL : Tendsto (fun ell => g.generator.U (Real.exp ell)) atTop atTop :=
    hU.comp Real.tendsto_exp_atTop
  filter_upwards [hUL.eventually (eventually_ge_atTop T)] with ell hEll
  intro s hs
  change 1≤s at hs
  let u := g.generator.U (Real.exp (ell+s-1))
  have hu : T≤u := hEll.trans (g.generator.distanceIso.symm.monotone (Real.exp_le_exp.mpr (by linarith : ell≤ell+s-1)))
  have hu0 : 0<u := hT.trans_le hu
  have ho : (u:ℂ)∈outer k n := lt_of_lt_of_le (by norm_num)
    (hr u (by simpa using hu) (by simp : |(0:ℝ)|≤0)).2.1
  have hD : (g.generator.D u:ℂ)≠0 := by exact_mod_cast (g.generator.D_pos u).ne'
  have hV := g.basis_potential_real c u
  change P k n c (u:ℂ)=Parametric.physicalPotential g.generator.scatteringProfile 1 c (g.generator.distance u) at hV
  change actualLogProfile g.hk n (relativeSource g.hk n c 0) (ell+(s-1)) -
      logJetSum Q N ell s = g.centralLogPotential c ell s-logJetSum Q N ell s
  congr 1
  unfold actualLogProfile relativeSource relativeJacobian centralLogPotential
  rw [show ell+(s-1)=ell+s-1 by ring]
  change (g.generator.distance u:ℂ)^4*(P k n c (shifted 0 u)*(Jplus k n (shifted 0 u)/(g.generator.D u:ℂ)))=_
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero]
  have hJ : Jplus k n (u:ℂ)=(g.generator.D u:ℂ) := Jplus_real k g.hk.le n hu0 ho
  rw [hJ,div_self hD,mul_one,hV]
  change (g.generator.distance (g.generator.U (Real.exp (ell+s-1))):ℂ)^4 *
    g.spatialPotential c (g.generator.distance (g.generator.U (Real.exp (ell+s-1))))=_
  rw [g.generator.distance_U]

theorem centralLogFrame_cont (v : State) (ell : ℝ) : Continuous (g.centralLogFrame c v ell) :=
  (continuous_iff_continuousAt.mpr (fun t => (g.innerFrame_rhs c v 0 t).continuousAt)).comp
    (show Continuous (fun s : ℝ => Real.exp (ell+s-1)) by fun_prop)

theorem centralLogFrame_bound (v : State) :
    ∃ A : ℝ, 0≤A ∧ ∀ ell s, ‖g.centralLogFrame c v ell s‖≤A := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  refine ⟨Real.exp K*‖v‖,by positivity,fun ell s => ?_⟩
  let t := Real.exp (ell+s-1)
  exact (h v 0 t (Real.exp_pos _).le (by simp)).1 t ⟨(Real.exp_pos _).le,le_rfl⟩

theorem centralLogFrame_limit (v : State) (ell : ℝ) :
    Tendsto (g.centralLogFrame c v ell) atTop (𝓝 (g.asymptoticData c v)) := by
  have h : Tendsto (fun s : ℝ => ell+s-1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_atTop_add_const_left atTop ell tendsto_id)
  exact (g.asymptoticData_limit c v).comp (Real.tendsto_exp_atTop.comp h)

theorem centralLogFrame_deriv (v : State) (ell s : ℝ) :
    let F := g.centralLogPotential c ell s
    let z := g.centralLogFrame c v ell s
    HasDerivAt (g.centralLogFrame c v ell)
      (-(logRadialPower ell s 2*(F*z.1)+logRadialPower ell s 1*(F*z.2)),
        logRadialPower ell s 3*(F*z.1)+logRadialPower ell s 2*(F*z.2)) s := by
  let t := Real.exp (ell+s-1)
  have hd : HasDerivAt (fun u : ℝ => Real.exp (ell+u-1)) t s := by
    simpa [t] using (((hasDerivAt_id s).const_add ell).sub_const 1).exp
  have h := (g.innerFrame_rhs c v 0 t).scomp s hd
  convert h using 1
  apply Prod.ext
  · simp only [centralLogPotential,centralLogFrame,logRadialPower,Real.exp_neg,Complex.ofReal_inv,
      frameRhs,regularC,regularS,zero_mul,Complex.cosh_zero,one_mul,if_pos rfl,Prod.smul_fst,smul_eq_mul]
    have ht : (t:ℂ)≠0 := by exact_mod_cast (Real.exp_pos (ell+s-1)).ne'
    change -(((t:ℂ)⁻¹)^2*((t:ℂ)^4*g.spatialPotential c t*(g.innerFrame c v 0 t).1)+
      (t:ℂ)⁻¹^1*((t:ℂ)^4*g.spatialPotential c t*(g.innerFrame c v 0 t).2))=
      (t:ℂ)*(-(t:ℂ)*g.spatialPotential c t*((g.innerFrame c v 0 t).1+(t:ℂ)*(g.innerFrame c v 0 t).2))
    field_simp [ht] <;> ring
  · simp only [centralLogPotential,centralLogFrame,logRadialPower,Real.exp_neg,Complex.ofReal_inv,
      frameRhs,regularC,regularS,zero_mul,Complex.cosh_zero,one_mul,if_pos rfl,Prod.smul_snd,smul_eq_mul]
    have ht : (t:ℂ)≠0 := by exact_mod_cast (Real.exp_pos (ell+s-1)).ne'
    change ((t:ℂ)⁻¹)^3*((t:ℂ)^4*g.spatialPotential c t*(g.innerFrame c v 0 t).1)+
      ((t:ℂ)⁻¹)^2*((t:ℂ)^4*g.spatialPotential c t*(g.innerFrame c v 0 t).2)=
      (t:ℂ)*(g.spatialPotential c t*((g.innerFrame c v 0 t).1+(t:ℂ)*(g.innerFrame c v 0 t).2))
    field_simp [ht] <;> ring

theorem centralLogFrame_equation (v : State) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    let P := g.asymptoticData c v
    let F := g.centralLogPotential c ell
    let z := g.centralLogFrame c v ell
    let h₁ := fun u => F u*(z u).1
    let h₂ := fun u => F u*(z u).2
    z s=(P.1+logRadialPower ell s 2*backwardLaplace 2 h₁ s+
        logRadialPower ell s 1*backwardLaplace 1 h₂ s,
      P.2-logRadialPower ell s 3*backwardLaplace 3 h₁ s-
        logRadialPower ell s 2*backwardLaplace 2 h₂ s) := by
  dsimp only
  let P := g.asymptoticData c v
  let F := g.centralLogPotential c ell
  let z := g.centralLogFrame c v ell
  let h₁ := fun u => F u*(z u).1
  let h₂ := fun u => F u*(z u).2
  obtain ⟨M,hM,hF⟩ := g.centralLogPotential_bound c
  obtain ⟨A,hA,hz⟩ := g.centralLogFrame_bound c v
  have hm₁ : StronglyMeasurable h₁ := ((g.centralLogPotential_cont c ell).mul (g.centralLogFrame_cont c v ell).fst).stronglyMeasurable
  have hm₂ : StronglyMeasurable h₂ := ((g.centralLogPotential_cont c ell).mul (g.centralLogFrame_cont c v ell).snd).stronglyMeasurable
  have hb₁ : ∀ u≥1, ‖h₁ u‖≤M*A := fun u _ => by
    rw [show ‖h₁ u‖=‖F u‖*‖(z u).1‖ by simp [h₁,norm_mul]]
    exact mul_le_mul (hF ell u) ((norm_fst_le _).trans (hz ell u)) (norm_nonneg _) hM
  have hb₂ : ∀ u≥1, ‖h₂ u‖≤M*A := fun u _ => by
    rw [show ‖h₂ u‖=‖F u‖*‖(z u).2‖ by simp [h₂,norm_mul]]
    exact mul_le_mul (hF ell u) ((norm_snd_le _).trans (hz ell u)) (norm_nonneg _) hM
  obtain ⟨h21,I21⟩ := logRadial_integral hm₁ (mul_nonneg hM hA) hb₁ ell hs (p:=2) (by decide)
  obtain ⟨h12,I12⟩ := logRadial_integral hm₂ (mul_nonneg hM hA) hb₂ ell hs (p:=1) (by decide)
  obtain ⟨h31,I31⟩ := logRadial_integral hm₁ (mul_nonneg hM hA) hb₁ ell hs (p:=3) (by decide)
  obtain ⟨h22,I22⟩ := logRadial_integral hm₂ (mul_nonneg hM hA) hb₂ ell hs (p:=2) (by decide)
  have U := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => (g.centralLogFrame_deriv c v ell u).fst) (h21.add h12).neg
    (continuous_fst.continuousAt.tendsto.comp (g.centralLogFrame_limit c v ell))
  have V := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => (g.centralLogFrame_deriv c v ell u).snd) (h31.add h22)
    (continuous_snd.continuousAt.tendsto.comp (g.centralLogFrame_limit c v ell))
  change (∫ u in Ioi s,-(logRadialPower ell u 2*h₁ u+logRadialPower ell u 1*h₂ u))=P.1-(z s).1 at U
  change (∫ u in Ioi s,logRadialPower ell u 3*h₁ u+logRadialPower ell u 2*h₂ u)=P.2-(z s).2 at V
  rw [integral_neg,integral_add h21 h12,I21,I12] at U
  rw [integral_add h31 h22,I31,I22] at V
  push_cast at U V
  apply Prod.ext
  · change (z s).1=P.1+logRadialPower ell s 2*backwardLaplace 2 h₁ s+
      logRadialPower ell s 1*backwardLaplace 1 h₂ s
    linear_combination U
  · change (z s).2=P.2-logRadialPower ell s 3*backwardLaplace 3 h₁ s-
      logRadialPower ell s 2*backwardLaplace 2 h₂ s
    linear_combination V

end M15.Normalized.ComplexGeometry.LogGeometry
