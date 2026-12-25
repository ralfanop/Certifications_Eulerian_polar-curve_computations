import M15_Jost540_L2Multiplier
import M15_Jost540_SobolevCore

/-! The closed form on the dense domain obtained from the closure of compact C¹
test-function graphs. Its exact threshold is inherited from the literal integral
identity, not by assuming the spectral conclusion. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

def coreDomain : Submodule ℝ H := coreGraph.map (LinearMap.fst ℝ H H)

def formDomain : Submodule ℝ H := closedGraph.map (LinearMap.fst ℝ H H)

theorem core_domain_contains (a : CoreTest) : a.pair.1 ∈ coreDomain :=
  ⟨a.pair,pair_mem_core a,rfl⟩

theorem core_domain_le : coreDomain ≤ formDomain := by
  rintro f ⟨z,hz,rfl⟩
  exact ⟨z, coreGraph.le_topologicalClosure hz,rfl⟩

theorem core_domain_orthogonal : coreDomainᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply annihilate_tests_eq_zero
  intro b
  exact (coreDomain.mem_orthogonal f).mp hf _ (core_domain_contains b)

theorem core_domain_dense : Dense (coreDomain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure,core_domain_orthogonal,
    Submodule.bot_orthogonal_eq_top]

theorem form_domain_dense : Dense (formDomain : Set H) :=
  core_domain_dense.mono core_domain_le

theorem form_domain_has_unique_derivative (f : H) (hf : f ∈ formDomain) :
    ∃! d : H, (f,d) ∈ closedGraph := by
  obtain ⟨z,hz,heq⟩ := hf
  have hz' : (f,z.2) ∈ closedGraph := by
    change z.1 = f at heq
    rw [← heq]
    exact hz
  exact ⟨z.2,hz',fun d hd => closedGraph_derivative_unique hd hz'⟩

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

def quadratic (z : H × H) : ℝ :=
  ‖z.2‖^2 + ⟪z.1,multiplier V C hV hC z.1⟫_ℝ

def bilinear (z w : H × H) : ℝ :=
  ⟪z.2,w.2⟫_ℝ + ⟪z.1,multiplier V C hV hC w.1⟫_ℝ

theorem bilinear_diag (z : H × H) :
    bilinear V C hV hC z z = quadratic V C hV hC z := by
  simp [bilinear,quadratic,real_inner_self_eq_norm_sq]

theorem bilinear_symm (z w : H × H) :
    bilinear V C hV hC z w = bilinear V C hV hC w z := by
  unfold bilinear
  rw [real_inner_comm w.2 z.2,multiplier_symm,real_inner_comm w.1]

theorem quadratic_cont : Continuous (quadratic V C hV hC) := by
  unfold quadratic
  exact (continuous_snd.norm.pow 2).add
    (continuous_inner.comp (continuous_fst.prodMk
      ((multiplier V C hV hC).continuous.comp continuous_fst)))

theorem quadratic_lower (z : H × H) :
    ‖z.2‖^2-C*‖z.1‖^2 ≤ quadratic V C hV hC z := by
  unfold quadratic
  linarith [(abs_le.mp (multiplier_inner_abs V C hV hC z.1)).1]

theorem quadratic_upper (z : H × H) :
    quadratic V C hV hC z ≤ ‖z.2‖^2+C*‖z.1‖^2 := by
  unfold quadratic
  linarith [(abs_le.mp (multiplier_inner_abs V C hV hC z.1)).2]

def shiftedEnergy (z : H × H) : ℝ :=
  quadratic V C hV hC z+(C+1)*‖z.1‖^2

theorem shiftedEnergy_lower (z : H × H) :
    ‖z.2‖^2+‖z.1‖^2 ≤ shiftedEnergy V C hV hC z := by
  unfold shiftedEnergy
  linarith [quadratic_lower V C hV hC z]

theorem shiftedEnergy_upper (z : H × H) :
    shiftedEnergy V C hV hC z ≤ ‖z.2‖^2+(2*C+1)*‖z.1‖^2 := by
  unfold shiftedEnergy
  linarith [quadratic_upper V C hV hC z]

theorem shiftedEnergy_norm_lower (z : H × H) :
    ‖z‖^2 ≤ shiftedEnergy V C hV hC z := by
  apply le_trans _ (shiftedEnergy_lower V C hV hC z)
  rw [Prod.norm_def,max_def]
  split <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

theorem shiftedEnergy_norm_upper (z : H × H) :
    shiftedEnergy V C hV hC z ≤ (2*C+2)*‖z‖^2 := by
  have h0 : 0 ≤ C := multiplier_bound_nonneg V C hC
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  apply (shiftedEnergy_upper V C hV hC z).trans
  nlinarith [mul_nonneg (show 0 ≤ 2*C+1 by linarith) (sub_nonneg.mpr h1)]

theorem shiftedEnergy_pos {z : H × H} (hz : z ≠ 0) :
    0 < shiftedEnergy V C hV hC z :=
  (pow_pos (norm_pos_iff.mpr hz) 2).trans_le (shiftedEnergy_norm_lower V C hV hC z)

theorem quadratic_on_core (a : CoreTest) :
    quadratic V C hV hC a.pair = ∫ x, a.df x^2+V x*a.f x^2 := by
  unfold quadratic
  rw [← real_inner_self_eq_norm_sq, multiplier_inner V C hV hC]
  change ⟪testLp a.df a.dcont a.dsupp,testLp a.df a.dcont a.dsupp⟫_ℝ +
    (∫ x, testLp a.f a.cont a.supp x * (V x * testLp a.f a.cont a.supp x)) = _
  rw [inner_test]
  have he : (∫ x, testLp a.f a.cont a.supp x * (V x * testLp a.f a.cont a.supp x)) =
      ∫ x, V x*a.f x^2 := by
    apply integral_congr_ae
    filter_upwards [testLp_ae a.f a.cont a.supp] with x hx
    rw [hx]
    ring
  have hsq : HasCompactSupport (fun x => a.f x^2) := by
    simpa only [pow_two,Pi.mul_apply] using (a.supp.mul_right (f' := a.f))
  rw [he,← integral_add
    ((a.dcont.mul a.dcont).integrable_of_hasCompactSupport (a.dsupp.mul_right))
    ((hV.mul (a.cont.pow 2)).integrable_of_hasCompactSupport (hsq.mul_left))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [pow_two]

theorem closed_nonneg_of_core (ha : ∀ a : CoreTest, 0 ≤ quadratic V C hV hC a.pair)
    (z : H × H) (hz : z ∈ closedGraph) : 0 ≤ quadratic V C hV hC z := by
  have hc : IsClosed {z : H × H | 0 ≤ quadratic V C hV hC z} :=
    isClosed_le continuous_const (quadratic_cont V C hV hC)
  have hs : (coreGraph : Set (H × H)) ⊆ {z | 0 ≤ quadratic V C hV hC z} := by
    rintro w ⟨a,rfl⟩
    exact ha a
  exact closure_minimal hs hc hz

theorem closed_nonneg_iff_core :
    (∀ z ∈ closedGraph, 0 ≤ quadratic V C hV hC z) ↔
      (∀ a : CoreTest, 0 ≤ quadratic V C hV hC a.pair) := by
  exact ⟨fun h a => h _ (pair_mem_closed a), closed_nonneg_of_core V C hV hC⟩

end M15.ClosedForm

namespace M15.Jost522.Fredholm.Eulerian
open M15.ClosedForm

def boundedPotential (c : ℝ) (x : ℝ) := v x-c*W x

theorem boundedPotential_cont (c : ℝ) : Continuous (boundedPotential c) :=
  v_cont.sub (continuous_const.mul W_cont)

def potentialCLM (c : ℝ) : H →L[ℝ] H :=
  multiplier (boundedPotential c) (2+8*|c|) (boundedPotential_cont c) (potential_uniform_bound c)

def eulerianClosedEnergy (c : ℝ) (z : H × H) : ℝ :=
  quadratic (boundedPotential c) (2+8*|c|) (boundedPotential_cont c) (potential_uniform_bound c) z

theorem eulerian_closed_energy_core (c : ℝ) (a : CoreTest) :
    eulerianClosedEnergy c a.pair = ∫ x, a.df x^2+(v x-c*W x)*a.f x^2 :=
  quadratic_on_core _ _ _ _ a

theorem eulerian_closed_threshold_iff (c : ℝ) :
    (∀ z ∈ closedGraph, 0 ≤ eulerianClosedEnergy c z) ↔ c ≤ staticCritical := by
  rw [show (∀ z ∈ closedGraph, 0 ≤ eulerianClosedEnergy c z) ↔
      (∀ a : CoreTest, 0 ≤ eulerianClosedEnergy c a.pair) from
    closed_nonneg_iff_core _ _ _ _]
  constructor
  · intro ha
    apply (eulerian_full_threshold_iff c).mp
    intro g dg hg hdg hgK hdgK
    let a : CoreTest := ⟨g,dg,hg,hdg,hgK,hdgK⟩
    simpa only [eulerian_closed_energy_core] using ha a
  · intro hc a
    rw [eulerian_closed_energy_core]
    exact eulerian_full_subcritical c hc a.f a.df a.deriv a.dcont a.supp a.dsupp

theorem eulerian_closed_supercritical (c : ℝ) (hc : staticCritical < c) :
    ∃ z ∈ closedGraph, eulerianClosedEnergy c z < 0 := by
  obtain ⟨g,dg,hg,hdg,hgK,hdgK,hneg⟩ := eulerian_full_supercritical c hc
  let a : CoreTest := ⟨g,dg,hg,hdg,hgK,hdgK⟩
  exact ⟨a.pair,pair_mem_closed a,(eulerian_closed_energy_core c a).trans_lt hneg⟩

theorem eulerian_closed_greatest_threshold :
    IsGreatest {c : ℝ | ∀ z ∈ closedGraph, 0 ≤ eulerianClosedEnergy c z} staticCritical :=
  ⟨(eulerian_closed_threshold_iff _).mpr le_rfl,fun c hc => (eulerian_closed_threshold_iff c).mp hc⟩

end M15.Jost522.Fredholm.Eulerian
