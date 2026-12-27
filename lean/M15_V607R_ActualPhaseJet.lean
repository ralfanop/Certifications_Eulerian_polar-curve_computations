import M15_V607R_ExponentialJet
import M15_V607Q_ActualResolvent

/-! The actual translated outgoing phase, including every nonprincipal
sheet, has absolute logarithmic coefficients after keeping exponential
causal damping outside the jet. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

def logarithmicRayPoint {k : ℝ} (hk : 0<k) (n : ℕ) (ell : ℝ) : ℝ :=
  (scaledGenerator k hk.le n).U (Real.exp ell)

theorem logarithmicRayPoint_tendsto {k : ℝ} (hk : 0<k) (n : ℕ) :
    Tendsto (logarithmicRayPoint hk n) atTop atTop :=
  (scaledGenerator k hk.le n).distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop

theorem logarithmicRayPoint_distance {k : ℝ} (hk : 0<k) (n : ℕ) (ell : ℝ) :
    (scaledGenerator k hk.le n).distance (logarithmicRayPoint hk n ell)=Real.exp ell :=
  (scaledGenerator k hk.le n).distance_U _

theorem logarithmicRayPoint_scaled {k : ℝ} (hk : 0<k) (n : ℕ) (ell v : ℝ) (hv : 1≤v) :
    sheetScaledPoint (scaledGenerator k hk.le n) (logarithmicRayPoint hk n ell) v=
      logarithmicRayPoint hk n (ell+Real.log v) := by
  unfold sheetScaledPoint rayScaledPoint
  rw [logarithmicRayPoint_distance,fixedScale_eq hv,logarithmicRayPoint,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hv)]

theorem sheetLogCoordinate_eq {k : ℝ} (hk : 0<k) (n : ℕ) (y ell v : ℝ) (hv : 1≤v) :
    sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) v=
      (v:ℂ)*actualLogProfile hk n (relativeDistance hk n y) (ell+Real.log v) := by
  unfold sheetScaledCoordinate
  dsimp only
  rw [logarithmicRayPoint_scaled hk n ell v hv,logarithmicRayPoint_distance]
  change continuedDistance k hk.le n (logarithmicRayPoint hk n (ell+Real.log v)) y/(Real.exp ell:ℂ)=_
  unfold actualLogProfile relativeDistance
  change _=(v:ℂ)*(continuedDistance k hk.le n (logarithmicRayPoint hk n (ell+Real.log v)) y/
    ((scaledGenerator k hk.le n).distance (logarithmicRayPoint hk n (ell+Real.log v)):ℂ))
  rw [logarithmicRayPoint_distance,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hv),Complex.ofReal_mul]
  field_simp [show (Real.exp ell:ℂ)≠0 by exact_mod_cast (Real.exp_pos ell).ne',
    show (v:ℂ)≠0 by exact_mod_cast (zero_lt_one.trans_le hv).ne'] <;> ring

theorem sheetLogJacobian_eq {k : ℝ} (hk : 0<k) (n : ℕ) (y ell v : ℝ) (hv : 1≤v) :
    sheetScaledJacobian hk n y (logarithmicRayPoint hk n ell) v=
      actualLogProfile hk n (relativeJacobian hk n y) (ell+Real.log v) := by
  unfold sheetScaledJacobian
  dsimp only
  rw [logarithmicRayPoint_scaled hk n ell v hv]
  rfl

theorem sheetLogSource_eq {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y ell v : ℝ) (hv : 1≤v) :
    sheetScaledPotential hk n c y (logarithmicRayPoint hk n ell) v=
      actualLogProfile hk n (relativeSource hk n c y) (ell+Real.log v) := by
  unfold sheetScaledPotential
  dsimp only
  rw [sheetLogJacobian_eq hk n y ell v hv,logarithmicRayPoint_scaled hk n ell v hv]
  rfl

theorem sheetLogCoordinate_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell v => sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) v) Q ∧
      ∀ v≥1, Q 0 v=Polynomial.C (v:ℂ) := by
  obtain ⟨P,hP,h⟩ := actual_relativeDistance_jet hk hn hy
  have hvb : WeightedLogBound (Ici (1:ℝ)) id (fun _ (v : ℝ) => (v:ℂ)) 0 :=
    weightedBound_of_constant (C:=1) (p:=1) zero_le_one (fun v hv => by
      simp [Real.norm_of_nonneg (zero_le_one.trans hv)])
  let Q := scaleLogJet (fun v : ℝ => (v:ℂ)) P
  have hQ := hP.scale (fun v hv => hv) Complex.continuous_ofReal.stronglyMeasurable hvb
  have h' := h.scale (fun v hv => hv) hvb
  have hj : HasWeightedLogJet (Ici (1:ℝ)) id
      (fun ell v => sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) v) Q := by
    intro N
    exact (h' N).congrOn (Eventually.of_forall fun ell v hv => by dsimp only; rw [sheetLogCoordinate_eq hk n y ell v hv])
  refine ⟨Q,hQ,hj,fun v hv => ?_⟩
  have hcoeff : (Q 0 v).natDegree≤0 := hQ.1 0 v
  have h0 := hj.scalar_layers hv 0
  have heq (ell : ℝ) : logLayerSum (fun m => Q m v) 0 ell = (Q 0 v).coeff 0 := by
    unfold logLayerSum
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,div_one]
    rw [eq_C_of_natDegree_le_zero hcoeff,Polynomial.eval_C,Polynomial.coeff_C_zero]
  have hh : Tendsto (fun ell => sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) v) atTop
      (𝓝 ((Q 0 v).coeff 0)) := by
    have hh' : Tendsto (fun ell => ‖sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) v-(Q 0 v).coeff 0‖) atTop (𝓝 0) := by
      simpa only [pow_zero,one_mul,heq] using h0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hh'
  have ht := (sheetScaledCoordinate_limit hk hn hy v).comp (logarithmicRayPoint_tendsto hk n)
  have he : (Q 0 v).coeff 0=(v:ℂ) :=
    tendsto_nhds_unique hh (by simpa only [Function.comp_def,fixedScale_eq hv] using ht)
  rw [eq_C_of_natDegree_le_zero hcoeff,he]

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
variable (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))

theorem sheetScaledCoordinate_integral_diff (hx : 0<x) (hd : d.R<x)
    {s v : ℝ} (hs : 1≤s) (hsv : s<v) :
    sheetScaledCoordinate hk n y x v-sheetScaledCoordinate hk n y x s=
      ∫ t in s..v,sheetScaledJacobian hk n y x t := by
  let g := scaledGenerator k hk.le n
  let F := fun t : ℝ => d.coordinate (g.U (g.distance x*t))/(g.distance x:ℂ)
  have hp := hx.trans_le (g.distance_ge hx.le)
  have hpc : (g.distance x:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hF (t : ℝ) (ht : t∈uIcc s v) : HasDerivAt F (sheetScaledJacobian hk n y x t) t := by
    have ht1 : 1≤t := by rw [uIcc_of_le hsv.le] at ht; exact hs.trans ht.1
    let u := g.U (g.distance x*t)
    have hu : x≤u := by simpa [u,rayScaledPoint] using rayScaledPoint_ge g hx.le ht1
    have h := (g.U_deriv (g.distance x*t)).comp t ((hasDerivAt_id t).const_mul (g.distance x))
    have hh := ((d.coordinate_deriv (hd.trans_le hu)).scomp t h).div_const (g.distance x:ℂ)
    convert hh using 1
    simp only [sheetScaledJacobian,sheetScaledPoint,rayScaledPoint,fixedScale_eq ht1]
    change Jplus k n (shifted y u)/(g.D u:ℂ)=
      ((g.D u)⁻¹*(g.distance x*1):ℝ) • Jplus k n (shifted y u)/(g.distance x:ℂ)
    rw [Complex.real_smul]
    push_cast
    field_simp [hpc,show (g.D u:ℂ)≠0 by exact_mod_cast (g.D_pos u).ne'] <;> ring
  have he := integral_eq_sub_of_hasDerivAt hF ((d.sheetScaledJacobian_cont (hk:=hk) hx hd.le).intervalIntegrable _ _)
  rw [he]
  have hc (t : ℝ) (ht : 1≤t) : F t=sheetScaledCoordinate hk n y x t := by
    unfold F sheetScaledCoordinate sheetScaledPoint rayScaledPoint
    simp only [fixedScale_eq ht]
    apply congrArg (fun z : ℂ => z/((scaledGenerator k hk.le n).distance x:ℂ))
    exact d.coordinate_exact (hd.le.trans (by simpa [sheetScaledPoint,rayScaledPoint,fixedScale_eq ht] using sheetScaledPoint_ge (scaledGenerator k hk.le n) hx.le t))
  rw [hc v (hs.trans hsv.le),hc s hs]

end RayData

def sheetLogDelta {k : ℝ} (hk : 0<k) (n : ℕ) (y ell : ℝ) (z : ℝ×ℝ) : ℂ :=
  -2*(sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) z.2-
    sheetScaledCoordinate hk n y (logarithmicRayPoint hk n ell) z.1-(z.2-z.1:ℝ))

theorem sheetLogDelta_jet {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    ∃ Q : ℕ→(ℝ×ℝ)→ℂ[X], JetAdmissible causalDomain Prod.snd Q ∧
      HasWeightedLogJet causalDomain Prod.snd (sheetLogDelta hk n y) Q ∧
      ∀ z∈causalDomain, Q 0 z=0 := by
  obtain ⟨P,hP,h,h0⟩ := sheetLogCoordinate_jet hk hn hy
  have hfst (z : ℝ×ℝ) (hz : z∈causalDomain) : z.1∈Ici (1:ℝ) := hz.1
  have hsnd (z : ℝ×ℝ) (hz : z∈causalDomain) : z.2∈Ici (1:ℝ) := causalWeight_ge z hz
  have hw1 (z : ℝ×ℝ) (hz : z∈causalDomain) : 0 ≤ z.1 ∧ z.1 ≤ z.2 := ⟨zero_le_one.trans hz.1,hz.2.le⟩
  have hw2 (z : ℝ×ℝ) (hz : z∈causalDomain) : 0 ≤ z.2 ∧ z.2 ≤ z.2 := ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩
  have h1 := h.pullback Prod.fst hfst hw1
  have h2 := h.pullback Prod.snd hsnd hw2
  have A1 := hP.pullback Prod.fst measurable_fst hfst hw1
  have A2 := hP.pullback Prod.snd measurable_snd hsnd hw2
  let d := fun z : ℝ×ℝ => ((z.2-z.1:ℝ):ℂ)
  have hd : WeightedLogBound causalDomain Prod.snd (fun _ => d) 0 :=
    weightedBound_of_constant (C:=1) (p:=1) zero_le_one (fun z hz => by
      simp only [d,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hz.2.le),one_mul,pow_one]
      linarith [hz.1])
  have hdm : StronglyMeasurable d := (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
  have hscale : WeightedLogBound causalDomain Prod.snd (fun _ _ => (-2:ℂ)) 0 :=
    weightedBound_of_constant (C:=2) (p:=0) (by norm_num) (fun z hz => by norm_num)
  let Q := scaleLogJet (fun _ => (-2:ℂ))
    (fun m z => P m z.2-P m z.1-constantLogJet d m z)
  have hj := ((h2.sub causalWeight_ge h1).sub causalWeight_ge (constantLogJet_hasJet hd)).scale causalWeight_ge hscale
  have ha := ((A2.sub causalWeight_ge A1).sub causalWeight_ge (constantLogJet_admissible hdm hd)).scale causalWeight_ge stronglyMeasurable_const hscale
  refine ⟨Q,ha,hj,fun z hz => ?_⟩
  simp only [Q,scaleLogJet,constantLogJet,if_pos rfl,h0 z.2 (hsnd z hz),h0 z.1 (hfst z hz),d,← Polynomial.C_sub,Complex.ofReal_sub,if_true,sub_self,mul_zero]

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)
include m

theorem sheetLogDelta_small :
    ∀ᶠ ell : ℝ in atTop, ∀ z∈causalDomain,
      ‖sheetLogDelta g.hk n (turnShift k n j) ell z‖≤z.2-z.1 := by
  let y := turnShift k n j
  have hU := logarithmicRayPoint_tendsto g.hk n
  filter_upwards [hU.eventually (eventually_gt_atTop m.cutoff),
    hU.eventually (sheetScaledJacobian_close_uniform g.hk g.hn (phase_turnShift g.hk g.hn j))] with ell hcut hJ
  intro z hz
  let x := logarithmicRayPoint g.hk n ell
  let d := m.ray hcut
  have hx := m.pos_of_cutoff hcut
  have hd := m.ray_R_lt hcut
  have hI := d.sheetScaledCoordinate_integral_diff (hk:=g.hk) hx hd hz.1 hz.2
  have hcont := d.sheetScaledJacobian_cont (hk:=g.hk) hx hd.le
  have hc : (∫ t in z.1..z.2,(1:ℂ))=(z.2-z.1:ℝ) := by simp [intervalIntegral.integral_const,Complex.real_smul]
  unfold sheetLogDelta
  rw [hI,← hc,← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    norm_mul,norm_neg,Complex.norm_ofNat]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=z.1) (b:=z.2)
    (f:=fun t => sheetScaledJacobian g.hk n y x t-1) (C:=1/4) (fun t ht => hJ t)
  rw [abs_of_nonneg (sub_nonneg.mpr hz.2.le)] at hh
  dsimp [y,x] at hh
  linarith [sub_nonneg.mpr hz.2.le]

/-- The actual phase has all absolute logarithmic layers after extracting
one fixed exponential damping factor. -/
theorem sheetLogPhase_jet :
    ∃ Q : ℕ→(ℝ×ℝ)→ℂ[X], JetAdmissible causalDomain Prod.snd Q ∧
      HasWeightedLogJet causalDomain Prod.snd
      (fun ell z => (Real.exp (z.2-z.1):ℂ)*sheetScaledPhase g.hk n (turnShift k n j)
        (logarithmicRayPoint g.hk n ell) z.1 z.2) Q := by
  obtain ⟨P,hP,h,h0⟩ := sheetLogDelta_jet g.hk g.hn (phase_turnShift g.hk g.hn j)
  let d := fun z : ℝ×ℝ => z.2-z.1
  have hd : ∀ z∈causalDomain, 0≤d z := fun z hz => sub_nonneg.mpr hz.2.le
  have hdm : Measurable d := measurable_snd.sub measurable_fst
  refine ⟨exponentialLogJet d P,exponentialLogJet_admissible causalWeight_ge hd hdm hP,?_⟩
  have hj := h.dampedExp causalWeight_ge hd h0 m.sheetLogDelta_small
  intro N
  apply (hj N).congrOn
  exact Eventually.of_forall fun ell z hz => by
    have heq : (Real.exp (-d z):ℂ)*Complex.exp (sheetLogDelta g.hk n (turnShift k n j) ell z)=
        (Real.exp (z.2-z.1):ℂ)*sheetScaledPhase g.hk n (turnShift k n j)
          (logarithmicRayPoint g.hk n ell) z.1 z.2 := by
      rw [sheetScaledPhase,if_pos hz.2,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
      congr 1
      simp only [sheetLogDelta,d,Complex.ofReal_neg,Complex.ofReal_sub]
      ring
    dsimp only
    rw [heq]

end MovingFamily
end M15.Normalized.ComplexGeometry
