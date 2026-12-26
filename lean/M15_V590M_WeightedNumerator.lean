import M15_V590M_ExponentialGrowth
import M15_V590M_BoundedAnalytic

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.CentralODE
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def damping (L x : ℝ) : ℂ := (Real.exp (-L*|x|):ℂ)

theorem damping_cont (L : ℝ) : Continuous (damping L) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul _root_.continuous_abs))

theorem damping_norm (L x : ℝ) : ‖damping L x‖ = Real.exp (-L*|x|) := by
  rw [damping,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem damping_ne (L x : ℝ) : damping L x ≠ 0 := by
  simp [damping,Real.exp_ne_zero]

theorem damping_mul (L M x : ℝ) : damping L x*damping M x = damping (L+M) x := by
  rw [damping,damping,damping,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

theorem damping_growth_cancel (L x : ℝ) : Real.exp (-L*|x|)*Real.exp (L*|x|)=1 := by
  rw [← Real.exp_add,show -L*|x|+L*|x|=0 by ring,Real.exp_zero]

theorem abs_min_max (x y : ℝ) : |min x y|+|max x y|=|x|+|y| := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

def weightedNumeratorRaw (L : ℝ) (q : ℂ) (xy : ℝ × ℝ) : ℂ :=
  damping L xy.1 * damping L xy.2 * d.numerator xy.1 xy.2 q

theorem weightedNumerator_cont (L : ℝ) {q : ℂ} (hq : q ∈ D) :
    Continuous (d.weightedNumeratorRaw L q) := by
  unfold weightedNumeratorRaw numerator
  exact (((damping_cont L).comp continuous_fst).mul ((damping_cont L).comp continuous_snd)).mul
    (((d.leftProper_solves hq).1.continuous.comp (continuous_fst.min continuous_snd)).mul
      ((d.rightProper_solves hq).1.continuous.comp (continuous_fst.max continuous_snd))).neg

theorem weightedNumerator_bound {L A : ℝ} (hA : 0 ≤ A) {q : ℂ}
    (h : ∀ x, ‖d.rightProper q x‖ ≤ A*Real.exp (L*|x|) ∧
      ‖d.leftProper q x‖ ≤ A*Real.exp (L*|x|)) (xy : ℝ × ℝ) :
    ‖d.weightedNumeratorRaw L q xy‖ ≤ A*A := by
  rcases xy with ⟨x,y⟩
  simp only [weightedNumeratorRaw,numerator,norm_mul,norm_neg,damping_norm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (h (min x y)).2 (h (max x y)).1 (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_
  rw [show Real.exp (-L*|x|)*Real.exp (-L*|y|) *
    (A*Real.exp (L*|min x y|)*(A*Real.exp (L*|max x y|))) =
      A*A * (Real.exp (-L*|x|)*Real.exp (-L*|y|)*Real.exp (L*|min x y|)*Real.exp (L*|max x y|)) by ring]
  simp only [← Real.exp_add]
  rw [show -L*|x| + -L*|y| + L*|min x y|+L*|max x y| = 0 by nlinarith [congrArg (fun z : ℝ => L*z) (abs_min_max x y)], Real.exp_zero,mul_one]

structure GrowthRegion where
  U : Set ℂ
  openU : IsOpen U
  subD : U ⊆ D
  L : ℝ
  Lpos : 1 ≤ L
  A : ℝ
  Apos : 0 ≤ A
  bound : ∀ q ∈ U, ∀ x : ℝ,
    ‖d.rightProper q x‖ ≤ A*Real.exp (L*|x|) ∧
    ‖d.leftProper q x‖ ≤ A*Real.exp (L*|x|)

variable {d} in
def GrowthRegion.numeratorBCF (e : d.GrowthRegion) (q : ℂ) :
    BoundedContinuousFunction (ℝ × ℝ) ℂ := by
  classical
  exact if h : q ∈ e.U then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (d.weightedNumeratorRaw e.L q) (d.weightedNumerator_cont e.L (e.subD h))
      (e.A*e.A) (d.weightedNumerator_bound e.Apos (e.bound q h))
    else 0

variable {d} in
theorem GrowthRegion.numeratorBCF_apply (e : d.GrowthRegion) {q : ℂ} (hq : q ∈ e.U)
    (xy : ℝ × ℝ) : e.numeratorBCF q xy = d.weightedNumeratorRaw e.L q xy := by
  simp [GrowthRegion.numeratorBCF,hq,BoundedContinuousFunction.coe_ofNormedAddCommGroup]

variable {d} in
theorem GrowthRegion.numeratorBCF_bound (e : d.GrowthRegion) {q : ℂ} (hq : q ∈ e.U) :
    ‖e.numeratorBCF q‖ ≤ e.A*e.A := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg e.Apos e.Apos)).mpr
  intro xy
  rw [e.numeratorBCF_apply hq]
  exact d.weightedNumerator_bound e.Apos (e.bound q hq) xy

variable {d} in
theorem GrowthRegion.numeratorBCF_analytic (e : d.GrowthRegion) :
    AnalyticOnNhd ℂ e.numeratorBCF e.U := by
  intro q hq
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp e.openU q hq
  let r := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : ball q (3*r) ⊆ e.U := (ball_subset_ball (by dsimp [r]; linarith)).trans hsub
  apply boundedMap_analytic hr (mul_nonneg e.Apos e.Apos)
  · intro xy z hz
    have h := (analyticAt_const (v:=damping e.L xy.1*damping e.L xy.2)).mul
      (d.numerator_analytic xy.1 xy.2 z (e.subD (hs hz)))
    apply h.congr
    filter_upwards [e.openU.mem_nhds (hs hz)] with w hw
    exact (e.numeratorBCF_apply hw xy).symm
  · intro z hz xy
    rw [e.numeratorBCF_apply (hs hz)]
    exact d.weightedNumerator_bound e.Apos (e.bound z (hs hz)) xy

theorem growthRegion_exists {q : ℂ} (hq : q ∈ D) :
    ∃ e : d.GrowthRegion, q ∈ e.U := by
  obtain ⟨r,L,A,hr,hL,hA,hs,hb⟩ := d.uniform_growth hq
  exact ⟨⟨ball q (3*r),isOpen_ball,hs,L,hL,A,hA,hb⟩,mem_ball_self (by positivity)⟩

end M15.Normalized.ComplexGeometry.CentralData
