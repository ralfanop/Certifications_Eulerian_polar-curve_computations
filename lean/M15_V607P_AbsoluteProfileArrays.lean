import M15_V607P_ActualPotentialGerm
import M15_V607H_MovingLogGerm

/-! Absolute coefficient arrays for the relative Jacobian and the full
rescaled source. Evaluating them at the translated logarithmic distance
ell+log v gives an all-order error uniform on the complete ray. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def absoluteJacobianArray {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) : ℕ→ℂ[X] :=
  Classical.choose (relativeJacobian_log_layers hk hn hy)

def absoluteSourceArray {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) : ℕ→ℂ[X] :=
  Classical.choose (relativeSource_log_layers hk hn c hy)

theorem absoluteJacobianArray_spec {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) :
    (∀ m, (absoluteJacobianArray hk hn hy m).natDegree≤m) ∧
      HasLogLayers (actualLogProfile hk n (relativeJacobian hk n y)) (absoluteJacobianArray hk hn hy) :=
  (Classical.choose_spec (relativeJacobian_log_layers hk hn hy)).1

theorem absoluteSourceArray_spec {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) :
    (∀ m, (absoluteSourceArray hk hn c hy m).natDegree≤m) ∧
      HasLogLayers (actualLogProfile hk n (relativeSource hk n c y)) (absoluteSourceArray hk hn c hy) :=
  (Classical.choose_spec (relativeSource_log_layers hk hn c hy)).1

theorem logLayerSum_eval_coeff (Q : ℕ→ℂ[X]) (hq : ∀ m, (Q m).natDegree≤m) (N : ℕ) (ell : ℝ) :
    logLayerSum Q N ell=∑ m ∈ Finset.range (N+1), (∑ a ∈ Finset.range (m+1),
      (Q m).coeff a*(Real.log ell:ℂ)^a)/(ell:ℂ)^m := by
  unfold logLayerSum
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq m))]

def translatedLogArray (Q : ℕ→ℂ[X]) (L : ℕ) (ell v : ℝ) : ℂ :=
  logLayerSum Q L (ell+Real.log (fixedScale v))

theorem translatedLogArray_cont (Q : ℕ→ℂ[X]) (L : ℕ) {ell : ℝ} (he : 0<ell) :
    Continuous (translatedLogArray Q L ell) := by
  have hv : Continuous (fun v => ell+Real.log (fixedScale v)) := continuous_const.add
    (continuous_iff_continuousAt.mpr fun v => (Real.continuousAt_log (fixedScale_pos v).ne').comp fixedScale_cont.continuousAt)
  have ht (v : ℝ) : 0<ell+Real.log (fixedScale v) := by
    have H : 0≤Real.log (fixedScale v) := Real.log_nonneg (le_max_left (1:ℝ) v)
    linarith
  have hlog : Continuous (fun v => Real.log (ell+Real.log (fixedScale v))) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact ContinuousAt.comp (g:=Real.log) (f:=fun v => ell+Real.log (fixedScale v)) (Real.continuousAt_log (ht v).ne') hv.continuousAt
  unfold translatedLogArray logLayerSum
  exact continuous_finset_sum _ fun m _ => (((Q m).continuous.comp (Complex.continuous_ofReal.comp hlog)).div
    ((Complex.continuous_ofReal.comp hv).pow m) (fun v => pow_ne_zero _ (by exact_mod_cast (ht v).ne')))

theorem translatedLogArray_error {f : ℝ→ℂ} {Q : ℕ→ℂ[X]} (h : HasLogLayers f Q) (L : ℕ) :
    ∀ᶠ ell : ℝ in atTop, ∀ v : ℝ,
      ‖f (ell+Real.log (fixedScale v))-translatedLogArray Q L ell v‖≤1/ell^L := by
  have h0 := (h L).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨T,hT⟩ := eventually_atTop.mp h0
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with ell he he0
  intro v
  let u := ell+Real.log (fixedScale v)
  have hu : ell≤u := le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))
  have hu0 := he0.trans_le hu
  have hh := (le_div_iff₀ (pow_pos hu0 L)).mpr (show ‖f u-logLayerSum Q L u‖*u^L≤1 by
    rw [mul_comm]; exact (hT u (he.trans hu)).le)
  exact hh.trans (div_le_div_of_nonneg_left zero_le_one (pow_pos he0 L) (pow_le_pow_left₀ he0.le hu _))

theorem actualLogProfile_at_scaledPoint {k : ℝ} (hk : 0<k) (n : ℕ) (f : ℝ→ℂ) {x : ℝ}
    (hx : 0<x) (v : ℝ) :
    f (sheetScaledPoint (scaledGenerator k hk.le n) x v)=
      actualLogProfile hk n f (Real.log ((scaledGenerator k hk.le n).distance x)+Real.log (fixedScale v)) := by
  let g := scaledGenerator k hk.le n
  have hp : 0<g.distance x := hx.trans_le (g.distance_ge hx.le)
  unfold actualLogProfile sheetScaledPoint rayScaledPoint
  rw [Real.exp_add,Real.exp_log hp,Real.exp_log (fixedScale_pos v)]

def absoluteJacobianApprox {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (x : ℝ) (L : ℕ) : ℝ→ℂ :=
  translatedLogArray (absoluteJacobianArray hk hn hy) L (Real.log ((scaledGenerator k hk.le n).distance x))

def absoluteSourceApprox {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ)
    {y : ℝ} (hy : phase k n y=1) (x : ℝ) (L : ℕ) : ℝ→ℂ :=
  translatedLogArray (absoluteSourceArray hk hn c hy) L (Real.log ((scaledGenerator k hk.le n).distance x))

theorem absoluteJacobianApprox_error {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (L : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, ‖sheetScaledJacobian hk n y x v-absoluteJacobianApprox hk hn hy x L v‖≤
      1/(Real.log ((scaledGenerator k hk.le n).distance x))^L := by
  have H := translatedLogArray_error (absoluteJacobianArray_spec hk hn hy).2 L
  filter_upwards [(log_distance_tendsto hk n).eventually H,eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro v
  change ‖relativeJacobian hk n y (sheetScaledPoint (scaledGenerator k hk.le n) x v)-
    absoluteJacobianApprox hk hn hy x L v‖≤_
  rw [actualLogProfile_at_scaledPoint hk n (relativeJacobian hk n y) hx0 v]
  exact hx v

theorem absoluteSourceApprox_error {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (L : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, ‖sheetScaledPotential hk n c y x v-absoluteSourceApprox hk hn c hy x L v‖≤
      1/(Real.log ((scaledGenerator k hk.le n).distance x))^L := by
  have H := translatedLogArray_error (absoluteSourceArray_spec hk hn c hy).2 L
  filter_upwards [(log_distance_tendsto hk n).eventually H,eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro v
  change ‖relativeSource hk n c y (sheetScaledPoint (scaledGenerator k hk.le n) x v)-
    absoluteSourceApprox hk hn c hy x L v‖≤_
  rw [actualLogProfile_at_scaledPoint hk n (relativeSource hk n c y) hx0 v]
  exact hx v

theorem actualSourceApprox_uniform_bound {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (L : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
      ‖sheetScaledPotential hk n c y x v‖≤C ∧ ‖absoluteSourceApprox hk hn c hy x L v‖≤C := by
  let C := ‖inverseFourth k n c‖+2
  have h := (ray_weight_limit hk hn c hy).norm.eventually_lt_const
    (show ‖inverseFourth k n c‖<C-1 by unfold C; linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ),absoluteSourceApprox_error hk hn c hy L,
    (log_distance_tendsto hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx hx0 herr hell
  intro v
  let u := sheetScaledPoint (scaledGenerator k hk.le n) x v
  have hu := hx.trans (sheetScaledPoint_ge (scaledGenerator k hk.le n) hx0 v)
  have h0 : ‖sheetScaledPotential hk n c y x v‖≤C-1 := by
    have H := (hT u hu).le
    convert H using 2
    change ((scaledGenerator k hk.le n).distance u:ℂ)^4*(P k n c (shifted y u)*
      (Jplus k n (shifted y u)/((scaledGenerator k hk.le n).D u:ℂ)))=_
    ring
  have h1 : 1/(Real.log ((scaledGenerator k hk.le n).distance x))^L≤1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ hell)
  refine ⟨h0.trans (by linarith),?_⟩
  have H := norm_sub_le_norm_sub_add_norm_sub (absoluteSourceApprox hk hn c hy x L v)
    (sheetScaledPotential hk n c y x v) 0
  simp only [sub_zero,norm_sub_rev (absoluteSourceApprox hk hn c hy x L v)] at H
  linarith [h0,(herr v).trans h1]

end M15.Normalized.ComplexGeometry
