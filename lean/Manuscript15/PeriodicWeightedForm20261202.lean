import Manuscript15.PeriodicWeightedInner20261202

noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedCoercivity20261202
open Manuscript15.PeriodicWeightedInner20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201

variable (T : ℝ) [Fact (0 < T)]

structure Background where
  m : ℝ
  amin : ℝ
  amax : ℝ
  a : AddCircle T → ℝ
  z : AddCircle T → ℝ
  hm : 8 ≤ m
  hmin : 0 < amin
  hA : amin ≤ amax
  ha : ∀ x, amin ≤ a x ∧ a x ≤ amax
  hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1
  hK : AEStronglyMeasurable (fun x => (K m (a x) (z x):ℂ)) (μ T)
  hV : AEStronglyMeasurable (fun x => (V m (a x) (z x):ℂ)) (μ T)

variable {T}
def k (b : Background T) (x : AddCircle T) := K b.m (b.a x) (b.z x)
def v (b : Background T) (x : AddCircle T) := V b.m (b.a x) (b.z x)

theorem k_bound (b : Background T) (x : AddCircle T) :
    |k b x| ≤ K b.m b.amin 0 := by
  unfold k
  rw [abs_of_pos (K_pos b.m (b.a x) (b.z x) b.hm
    (b.hmin.trans_le (b.ha x).1) (b.hz x).1)]
  exact (K_bounds b.m (b.a x) b.amin b.amax (b.z x) b.hm b.hmin
    (b.ha x).1 (b.ha x).2 (b.hz x).1 (b.hz x).2).2

theorem v_bound (b : Background T) (x : AddCircle T) :
    |v b x| ≤ b.m*K b.m b.amin 0 := by
  unfold v
  rw [abs_of_pos (V_pos b.m (b.a x) (b.z x) b.hm
    (b.hmin.trans_le (b.ha x).1) (b.hz x).1 (b.hz x).2)]
  exact (V_bounds b.m (b.a x) b.amin b.amax (b.z x) b.hm b.hmin
    (b.ha x).1 (b.ha x).2 (b.hz x).1 (b.hz x).2).2

def form (b : Background T) (f g : Seq) : ℂ :=
  weightedInner T (k b) (physicalDerivative T f) (physicalDerivative T g)+
  weightedInner T (v b) (inclusion T f) (inclusion T g)

theorem form_add (b : Background T) (f g h : Seq) :
    form b (f+g) h = form b f h + form b g h := by
  unfold form
  simp only [map_add]
  rw [weighted_inner_add_left T (k b) _ _ _ _ b.hK (k_bound b),
    weighted_inner_add_left T (v b) _ _ _ _ b.hV (v_bound b)]
  ring

theorem form_smul (b : Background T) (f g : Seq) (c : ℂ) :
    form b (c • f) g = (starRingEnd ℂ) c * form b f g := by
  unfold form
  simp only [map_smul,weighted_inner_smul_left]
  ring

theorem form_hermitian (b : Background T) (f g : Seq) :
    (starRingEnd ℂ) (form b g f) = form b f g := by
  unfold form
  rw [map_add,weighted_inner_hermitian,weighted_inner_hermitian]

theorem density_measurable (b : Background T) (f : Seq) :
    AEStronglyMeasurable (weightedDensity T b.m b.a b.z f) (μ T) := by
  have hk : AEStronglyMeasurable (k b) (μ T) := by
    change AEStronglyMeasurable (fun x => K b.m (b.a x) (b.z x)) (μ T)
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable b.hK
  have hv : AEStronglyMeasurable (v b) (μ T) := by
    change AEStronglyMeasurable (fun x => V b.m (b.a x) (b.z x)) (μ T)
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable b.hV
  have hd := Lp.aestronglyMeasurable (physicalDerivative T f)
  have hf := Lp.aestronglyMeasurable (inclusion T f)
  exact (hk.mul (hd.norm.pow 2)).add (hv.mul (hf.norm.pow 2))

theorem form_diagonal (b : Background T) (f : Seq) :
    (form b f f).re = energy T b.m b.a b.z f := by
  unfold form energy
  rw [Complex.add_re,
    weighted_inner_diagonal T (k b) _ _ b.hK (k_bound b),
    weighted_inner_diagonal T (v b) _ _ b.hV (v_bound b)]
  have hk : AEStronglyMeasurable (k b) (μ T) := by
    change AEStronglyMeasurable (fun x => K b.m (b.a x) (b.z x)) (μ T)
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable b.hK
  have hv : AEStronglyMeasurable (v b) (μ T) := by
    change AEStronglyMeasurable (fun x => V b.m (b.a x) (b.z x)) (μ T)
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable b.hV
  have hdi : Integrable (fun x => k b x*‖physicalDerivative T f x‖^2) (μ T) := by
    apply (square_integrable T (physicalDerivative T f)).bdd_mul hk
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact k_bound b x
  have hfi : Integrable (fun x => v b x*‖inclusion T f x‖^2) (μ T) := by
    apply (square_integrable T (inclusion T f)).bdd_mul hv
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact v_bound b x
  rw [← integral_add hdi hfi]
  rfl

theorem form_equiv (b : Background T) (f : Seq) :
    lower T b.m b.amax*‖f‖^2 ≤ (form b f f).re ∧
      (form b f f).re ≤ upper T b.m b.amin*‖f‖^2 := by
  rw [form_diagonal]
  exact energy_equivalence T b.m b.amin b.amax b.a b.z f b.hm b.hmin b.hA
    b.ha b.hz (density_measurable b f)

def energyCore (b : Background T) : InnerProductSpace.Core ℂ Seq where
  inner := form b
  conj_inner_symm := form_hermitian b
  add_left := form_add b
  smul_left f g c := form_smul b f g c
  re_inner_nonneg f := le_trans
    (mul_nonneg (lower_pos T b.m b.amin b.amax b.hm b.hmin b.hA).le (sq_nonneg _))
    (form_equiv b f).1
  definite f hf := by
    by_contra hn
    have hp := energy_positive T b.m b.amin b.amax b.a b.z f hn b.hm b.hmin b.hA
      b.ha b.hz (density_measurable b f)
    rw [← form_diagonal b f,hf] at hp
    simpa using hp

end Manuscript15.PeriodicWeightedForm20261202
#print axioms Manuscript15.PeriodicWeightedForm20261202.k_bound
#print axioms Manuscript15.PeriodicWeightedForm20261202.v_bound
#print axioms Manuscript15.PeriodicWeightedForm20261202.form_add
#print axioms Manuscript15.PeriodicWeightedForm20261202.form_smul
#print axioms Manuscript15.PeriodicWeightedForm20261202.form_hermitian
#print axioms Manuscript15.PeriodicWeightedForm20261202.density_measurable
#print axioms Manuscript15.PeriodicWeightedForm20261202.form_diagonal
#print axioms Manuscript15.PeriodicWeightedForm20261202.form_equiv
#print axioms Manuscript15.PeriodicWeightedForm20261202.energyCore
