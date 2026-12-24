import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log


/-! M15 v502, Corollary 9.5 and Proposition 9.7.
The dimensional factor and its strict decrease reuse the historical
CircuitActionReduction scalar argument. The product patch length is the
stated ansatz input; no geometric consistent truncation or UV claim. -/
noncomputable section
namespace M15.Semantic502.Dimension
open Real

def cSq (D : ℝ) := 2*(D-1)/(D-2)
def c (D : ℝ) := √(cSq D)
def halfLength (D : ℝ) := π*c D/2
def L1 : ℝ := √5
def L2 : ℝ := √8

-- Replayed argument from CircuitActionReduction.dim_factor_excess.
theorem coefficient_split {D : ℝ} (hD : 2 < D) : cSq D = 2+2/(D-2) := by
  unfold cSq
  field_simp [show D-2 ≠ 0 by linarith]
  ring

theorem coefficient_gt_two {D : ℝ} (hD : 2 < D) : 2 < cSq D := by
  rw [coefficient_split hD]
  have hp : 0 < 2/(D-2) := div_pos (by norm_num) (by linarith)
  linarith

theorem coefficient_decreases {D E : ℝ} (hD : 2 < D) (hDE : D < E) :
    cSq E < cSq D := by
  rw [coefficient_split hD, coefficient_split (by linarith : 2 < E)]
  have h : 2/(E-2) < 2/(D-2) := by
    apply (div_lt_div_iff₀ (by linarith : 0 < E-2) (by linarith : 0 < D-2)).2
    linarith
  linarith

theorem c_pos {D : ℝ} (hD : 2 < D) : 0 < c D := by
  unfold c
  exact sqrt_pos.2 (by linarith [coefficient_gt_two hD])

theorem c_square {D : ℝ} (hD : 2 < D) : c D ^ 2 = cSq D :=
  sq_sqrt (by linarith [coefficient_gt_two hD])

theorem c_decreases {D E : ℝ} (hD : 2 < D) (hDE : D < E) :
    c E < c D := by
  unfold c
  exact sqrt_lt_sqrt (by linarith [coefficient_gt_two (by linarith : 2 < E)]) (coefficient_decreases hD hDE)

theorem halfLength_decreases {D E : ℝ} (hD : 2 < D) (hDE : D < E) :
    halfLength E < halfLength D := by
  unfold halfLength
  linarith [mul_lt_mul_of_pos_left (c_decreases hD hDE) pi_pos]

-- Corollary 9.5: L1 and L2 are the specified exact values, not a proof of
-- their ordering in the Lagrange and Markoff spectra.
theorem c_six_lagrange : c 6 / 2 = L1/L2 := by
  have hp : 0 < c 6 := c_pos (by norm_num)
  have hq : 0 < L1/L2 := by unfold L1 L2; positivity
  have h1 : (c 6 / 2)^2 = 5/8 := by
    rw [div_pow, c_square (by norm_num : (2:ℝ)<6)]
    norm_num [cSq]
  have h2 : (L1/L2)^2 = 5/8 := by
    unfold L1 L2
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ)≤5), sq_sqrt (by norm_num : (0:ℝ)≤8)]
  nlinarith

theorem halfLength_six : halfLength 6 = π*L1/L2 := by
  unfold halfLength
  rw [show π*c 6/2 = π*(c 6/2) by ring, c_six_lagrange]
  ring

def ell (D : ℝ) : ℂ := Complex.I * (halfLength D : ℂ)

theorem ell_six : ell 6 = Complex.I * (π : ℂ) * (L1 : ℂ)/(L2 : ℂ) := by
  unfold ell
  rw [halfLength_six]
  push_cast
  ring

theorem ell_six_modulus : ‖ell 6‖ = π*L1/L2 := by
  rw [ell, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, halfLength_six]
  apply abs_of_nonneg
  unfold L1 L2
  positivity

-- (toroidal condition): square both positive lengths, not assume their inequality.
theorem fit_iff {D : ℝ} (hD : 2 < D) (h10 : D < 10) :
    π*c D < π*√(10-D) ↔ cSq D < 10-D := by
  rw [mul_lt_mul_left pi_pos]
  have hs : 0 ≤ √(10-D) := sqrt_nonneg _
  have hd := (c_pos hD).le
  have he : (√(10-D))^2 = 10-D := sq_sqrt (by linarith)
  constructor
  · intro h
    have := (sq_lt_sq₀ hd hs).2 h
    rwa [c_square hD,he] at this
  · intro h
    apply (sq_lt_sq₀ hd hs).1
    rwa [c_square hD,he]

-- Exact open interval (D-5)^2<7, for all real D>2.
theorem fit_window {D : ℝ} (hD : 2 < D) :
    cSq D < 10-D ↔ (D-5)^2 < 7 := by
  unfold cSq
  rw [div_lt_iff₀ (by linarith : 0 < D-2)]
  constructor <;> intro h <;> nlinarith

-- Natural parameter of the restricted ten-dimensional product;
-- prove the entire classification, not three isolated samples.
theorem compact_dimensions (k : ℕ) (hk : 0 < k) (hD : 2 < 10-2*(k:ℝ)) :
    cSq (10-2*(k:ℝ)) < 10-(10-2*(k:ℝ)) ↔ k=2 ∨ k=3 := by
  have hk4r : (k:ℝ) < 4 := by linarith
  have hk4 : k < 4 := by exact_mod_cast hk4r
  have hkcases : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hkcases with rfl|rfl|rfl <;> norm_num [cSq]

theorem fit_dimensions (k : ℕ) (hk : 0 < k) (hD : 2 < 10-2*(k:ℝ)) :
    π*c (10-2*(k:ℝ)) < π*√(10-(10-2*(k:ℝ))) ↔ k=2 ∨ k=3 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [fit_iff hD (by linarith)]
  exact compact_dimensions k hk hD

theorem six_unique_minimum {D : ℝ} (hD : D=4 ∨ D=6) :
    π*L1/L2 ≤ halfLength D ∧ (halfLength D = π*L1/L2 ↔ D=6) := by
  have h := halfLength_decreases (by norm_num : (2:ℝ)<4) (by norm_num : (4:ℝ)<6)
  rw [halfLength_six] at h
  rcases hD with rfl|rfl
  · exact ⟨h.le, by constructor <;> intro he <;> linarith⟩
  · simp [halfLength_six]

theorem toroidal_minimum :
    IsLeast (halfLength '' ({4,6} : Set ℝ)) (π*L1/L2) := by
  refine ⟨⟨6,by simp,halfLength_six⟩,?_⟩
  rintro y ⟨D,hD,rfl⟩
  exact (six_unique_minimum (by simpa using hD)).1

-- (16.1) charge normalization at the throat from its squared constraint.
theorem throat_charge {D a₀ Q : ℝ} {k : ℕ} (hD : 2 < D) (ha : 0 < a₀)
    (hQ : 0 < Q) (h : Q^2=2*(D-1)*(D-2)*(a₀^k)^2) :
    Q=√(2*(D-1)*(D-2))*a₀^k := by
  have hp : 0 ≤ 2*(D-1)*(D-2) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hr : 0 ≤ √(2*(D-1)*(D-2))*a₀^k := by positivity
  have he : (√(2*(D-1)*(D-2))*a₀^k)^2=Q^2 := by
    rw [mul_pow, sq_sqrt hp, h]
  nlinarith
end M15.Semantic502.Dimension


/-! M15 v502 Proposition 9.8. First ten lemmas from the historical
KSMaxwellPhase candidate (same proof bodies, renamed namespace, selective imports).
The new results below close the continuous-chamber and positive quadratic
form bridges. The diagonal coefficients are the coherent-volume phases. -/
noncomputable section
open Finset Set

namespace M15.Semantic502.Maxwell

def gap (a b c d : ℝ) : ℝ := d+c-b-a
def phaseSum (a b c d t : ℝ) : ℝ := |a+t|+|b+t|+|c+t|+|d+t|

theorem median_lower (a b c d t : ℝ) :
    gap a b c d ≤ phaseSum a b c d t := by
  unfold gap phaseSum
  linarith [neg_le_abs (a+t),neg_le_abs (b+t),le_abs_self (c+t),le_abs_self (d+t)]

theorem median_attains (a b c d t : ℝ) (hab : a≤b) (_hbc : b≤c)
    (hcd : c≤d) (htb : b≤ -t) (htc : -t≤c) :
    phaseSum a b c d t=gap a b c d := by
  unfold phaseSum gap
  rw [abs_of_nonpos (by linarith : a+t≤0),
      abs_of_nonpos (by linarith : b+t≤0),
      abs_of_nonneg (by linarith : 0≤c+t),
      abs_of_nonneg (by linarith : 0≤d+t)]
  ring

theorem median_minimum (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    IsLeast (Set.range (phaseSum a b c d)) (gap a b c d) := by
  refine ⟨⟨-b, median_attains a b c d (-b) hab hbc hcd (by linarith) (by linarith)⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact median_lower a b c d t

theorem shift_allowable_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∃ t : ℝ, phaseSum a b c d t<Real.pi) ↔ gap a b c d<Real.pi := by
  constructor
  · rintro ⟨t,ht⟩
    exact (median_lower a b c d t).trans_lt ht
  · intro h
    refine ⟨-b, ?_⟩
    rw [median_attains a b c d (-b) hab hbc hcd (by linarith) (by linarith)]
    exact h

def pairPhase (a b c d u v : ℝ) : ℝ := (a+b+c+d)/2-u-v
def phases (a b c d : ℝ) : List ℝ :=
  [pairPhase a b c d a b,pairPhase a b c d a c,pairPhase a b c d a d,
   pairPhase a b c d b c,pairPhase a b c d b d,pairPhase a b c d c d]

theorem pair_shift (a b c d u v t : ℝ) :
    pairPhase (a+t) (b+t) (c+t) (d+t) (u+t) (v+t) =
      pairPhase a b c d u v := by unfold pairPhase; ring

theorem pair_abs_bound (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (q : ℝ) (hq : q ∈ phases a b c d) :
    |q|≤gap a b c d/2 := by
  simp only [phases,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply abs_le.mpr <;> unfold gap pairPhase <;> constructor <;> linarith

theorem maxwell_lift_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∀ q ∈ phases a b c d, |q|<Real.pi/2) ↔ gap a b c d<Real.pi := by
  constructor
  · intro h
    have hq := h (pairPhase a b c d a b) (by simp [phases])
    have h1 := (abs_lt.mp hq).2
    unfold pairPhase gap at *
    linarith
  · intro h q hq
    have hb := pair_abs_bound a b c d hab hbc hcd q hq
    linarith

theorem cos_iff_in_chamber (q : ℝ) (hq : |q|≤Real.pi) :
    0<Real.cos q ↔ |q|<Real.pi/2 := by
  constructor
  · intro h
    by_contra! hn
    by_cases hp : 0≤q
    · rw [abs_of_nonneg hp] at hq hn
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hn
        (show q≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
      linarith
    · have hp' : q≤0 := le_of_not_ge hp
      rw [abs_of_nonpos hp'] at hq hn
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hn
        (show -q≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
      rw [Real.cos_neg] at hc
      linarith
  · intro h
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp h)

theorem maxwell_cos_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hch : ∀ q ∈ phases a b c d, |q|≤Real.pi) :
    (∀ q ∈ phases a b c d, 0<Real.cos q) ↔ gap a b c d<Real.pi := by
  rw [← maxwell_lift_iff a b c d hab hbc hcd]
  exact ⟨fun h q hq => (cos_iff_in_chamber q (hch q hq)).mp (h q hq),
    fun h q hq => (cos_iff_in_chamber q (hch q hq)).mpr (h q hq)⟩

theorem maxwell_conformal_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hch : ∀ q ∈ phases a b c d, |q|≤Real.pi) :
    (∀ q ∈ phases a b c d, 0<Real.cos q) ↔
      ∃ t : ℝ, phaseSum a b c d t<Real.pi :=
  (maxwell_cos_iff a b c d hab hbc hcd hch).trans
    (shift_allowable_iff a b c d hab hbc hcd).symm

-- A continuous positive cosine path from zero cannot cross the first zero.
theorem positive_path_in_chamber (f : ℝ → ℝ) (hf : Continuous f)
    (h0 : f 0 = 0) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < Real.cos (f t)) :
    |f 1| < Real.pi/2 := by
  have hupper : f 1 < Real.pi/2 := by
    by_contra! hn
    have hm : Real.pi/2 ∈ Icc (f 0) (f 1) := ⟨by rw [h0]; linarith [Real.pi_pos],hn⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf.continuousOn hm
    have h := hp t ht
    rw [he,Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)
  have hlower : -Real.pi/2 < f 1 := by
    by_contra! hn
    have hm : -Real.pi/2 ∈ Icc (f 1) (f 0) := ⟨hn,by rw [h0]; linarith [Real.pi_pos]⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hf.continuousOn hm
    have h := hp t ht
    rw [he,show -Real.pi/2 = -(Real.pi/2) by ring,Real.cos_neg,Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)
  exact abs_lt.mpr ⟨by linarith,hupper⟩

-- No ordering hypothesis along the path is required, only at the endpoint;
-- positivity of all six cosine weights is assumed along the path.
theorem maxwell_path_necessity (a b c d : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (h0a : a 0=0) (h0b : b 0=0) (h0c : c 0=0) (h0d : d 0=0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ q ∈ phases (a t) (b t) (c t) (d t), 0<Real.cos q) :
    gap (a 1) (b 1) (c 1) (d 1)<Real.pi := by
  let f : ℝ → ℝ := fun t => pairPhase (a t) (b t) (c t) (d t) (a t) (b t)
  have hf : Continuous f := by
    unfold f pairPhase
    exact (((ha.add hb).add hc).add hd).div_const 2 |>.sub ha |>.sub hb
  have hzero : f 0=0 := by simp [f,pairPhase,h0a,h0b,h0c,h0d]
  have hcos : ∀ t ∈ Icc (0:ℝ) 1, 0<Real.cos (f t) := by
    intro t ht
    exact hp t ht _ (by simp [f,phases])
  have hbound := (abs_lt.mp (positive_path_in_chamber f hf hzero hcos)).2
  unfold f pairPhase at hbound
  unfold gap
  linarith

-- Explicit radial path lies entirely in the positive Maxwell chamber.
theorem radial_path_sufficient (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hg : gap a b c d<Real.pi) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ q ∈ phases (t*a) (t*b) (t*c) (t*d), 0<Real.cos q := by
  have ha' := mul_le_mul_of_nonneg_left hab ht.1
  have hb' := mul_le_mul_of_nonneg_left hbc ht.1
  have hc' := mul_le_mul_of_nonneg_left hcd ht.1
  have hg0 : 0 ≤ gap a b c d := by unfold gap; linarith
  have hg' : gap (t*a) (t*b) (t*c) (t*d) < Real.pi := by
    rw [show gap (t*a) (t*b) (t*c) (t*d) = t*gap a b c d by unfold gap; ring]
    have h := mul_le_mul_of_nonneg_right ht.2 hg0
    linarith
  intro q hq
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ((maxwell_lift_iff _ _ _ _ ha' hb' hc').2 hg' q hq))

-- (9.8) exact path criterion; this gives the component of zero in the
-- diagonal model, not merely a fixed arbitrary principal-phase assumption.
theorem connected_phase_chamber_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∃ A B C D : ℝ → ℝ, Continuous A ∧ Continuous B ∧ Continuous C ∧ Continuous D ∧
      A 0=0 ∧ B 0=0 ∧ C 0=0 ∧ D 0=0 ∧ A 1=a ∧ B 1=b ∧ C 1=c ∧ D 1=d ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ q ∈ phases (A t) (B t) (C t) (D t), 0<Real.cos q)
      ↔ gap a b c d<Real.pi := by
  constructor
  · rintro ⟨A,B,C,D,hA,hB,hC,hD,hA0,hB0,hC0,hD0,hA1,hB1,hC1,hD1,hp⟩
    simpa [hA1,hB1,hC1,hD1] using maxwell_path_necessity A B C D hA hB hC hD hA0 hB0 hC0 hD0 hp
  · intro h
    refine ⟨fun t=>t*a,fun t=>t*b,fun t=>t*c,fun t=>t*d,
      continuous_id.mul continuous_const,continuous_id.mul continuous_const,
      continuous_id.mul continuous_const,continuous_id.mul continuous_const,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩
    exact fun t ht => radial_path_sufficient a b c d hab hbc hcd h t ht

-- Positive diagonal quadratic form with arbitrary positive moduli.
open scoped BigOperators
theorem diagonal_quadratic_iff {ι : Type*} [Fintype ι] (w q : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    (∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, w i*Real.cos (q i)*(x i)^2) ↔
      ∀ i, 0 < Real.cos (q i) := by
  classical
  constructor
  · intro h i
    let x : ι → ℝ := fun j => if j=i then 1 else 0
    have hx : x ≠ 0 := by
      intro he
      have hh := congrFun he i
      simp [x] at hh
    have hh := h x hx
    have he : (∑ j, w j * Real.cos (q j) * (x j)^2) = w i*Real.cos (q i) := by
      simp [x,apply_ite,Finset.mul_sum,Finset.sum_ite_eq']
    rw [he] at hh
    exact pos_of_mul_pos_right hh (hw i).le
  · intro h x hx
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hzero
      exact hx (funext hzero)
    apply Finset.sum_pos'
    · intro j hj
      exact mul_nonneg (mul_pos (hw j) (h j)).le (sq_nonneg _)
    · exact ⟨i,Finset.mem_univ _,mul_pos (mul_pos (hw i) (h i)) (sq_pos_of_ne_zero hi)⟩

end M15.Semantic502.Maxwell


/-! Proposition 9.9, v502. Coherent determinant lift and arbitrary
complex N×N logarithmic tangents. No restriction to diagonal matrices.
The actual differential of the reflection is represented by the
logarithmic tangent transformation, not the coupled Einstein PDE. -/
noncomputable section
namespace M15.Semantic502.Reflection
open Matrix
variable {N : ℕ}
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def reflectG (u : ℂ) (G : Mat N) : Mat N := Complex.exp (-2*u) • G

-- The coherent determinant logarithm is N*u; the reflected root uses -u.
theorem reflect_twice (u : ℂ) (G : Mat N) : reflectG (-u) (reflectG u G)=G := by
  unfold reflectG
  rw [smul_smul,← Complex.exp_add,show -2 * -u + -2*u = 0 by ring,Complex.exp_zero,one_smul]

theorem preserves_conformal (u : ℂ) (G : Mat N) :
    ∃ z : ℂ, z ≠ 0 ∧ reflectG u G=z • G :=
  ⟨Complex.exp (-2*u),Complex.exp_ne_zero _,rfl⟩

theorem determinant_reflection (u : ℂ) (G : Mat N) (h : G.det=Complex.exp ((N:ℂ)*u)) :
    (reflectG u G).det = G.det⁻¹ := by
  rw [reflectG,Matrix.det_smul,h,Fintype.card_fin,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_neg]
  congr 1
  ring

theorem coherent_lift (u : ℂ) (G : Mat N) (h : G.det=Complex.exp ((N:ℂ)*u)) :
    (reflectG u G).det=Complex.exp ((N:ℂ)*(-u)) := by
  rw [determinant_reflection u G h,h,← Complex.exp_neg]
  congr 1
  ring

def tangent (X : Mat N) : Mat N := X - (2*trace X/(N:ℂ)) • (1 : Mat N)
def metric (D : ℂ) (X : Mat N) : ℂ := trace (X*X)/2 + trace X^2/(2*(D-2))

theorem trace_tangent (hN : N ≠ 0) (X : Mat N) : trace (tangent X) = -trace X := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [tangent,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  field_simp [hn]
  ring

theorem tangent_twice (hN : N ≠ 0) (X : Mat N) : tangent (tangent X)=X := by
  unfold tangent at ⊢
  rw [show trace (X-(2*trace X/(N:ℂ)) • (1 : Mat N)) = -trace X from trace_tangent hN X]
  rw [show 2 * -trace X / (N:ℂ) = -(2*trace X/(N:ℂ)) by ring,neg_smul,sub_neg_eq_add,sub_add_cancel]

-- Invariance of trace(X²) for non-diagonal complex matrices.
theorem trace_square_tangent (hN : N ≠ 0) (X : Mat N) :
    trace (tangent X * tangent X)=trace (X*X) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN
  unfold tangent
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  field_simp [hn]
  ring

-- The printed bilinear metric, including its trace-square term.
theorem moduli_metric_invariant (hN : N ≠ 0) (D : ℂ) (X : Mat N) :
    metric D (tangent X) = metric D X := by
  unfold metric
  rw [trace_square_tangent hN,trace_tangent hN,neg_sq]

-- (ks-moduli-volume-shape): verified exact decomposition with traceless shape.
theorem volume_shape_decomposition (D u : ℂ) (Y : Mat N)
    (hY : trace Y=0) (hD : D ≠ 2) :
    metric D (u • (1 : Mat N)+Y)
       = (N:ℂ)*(D+(N:ℂ)-2)/(2*(D-2))*u^2+trace (Y*Y)/2 := by
  have hd : D-2 ≠ 0 := sub_ne_zero.mpr hD
  unfold metric
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,hY,mul_zero,add_zero,zero_add]
  field_simp [hd]
  ring

end M15.Semantic502.Reflection

noncomputable section
namespace M15.Semantic502.Angular

-- Section 9, eqs. ew-angular-transition, ew-angular-critical.
def angularIndex (l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ)+1)
def criticalQuartic (L : ℝ) : ℝ := (4*L^2-246*L-412)/96

theorem scalar_quadratic (j L : ℝ) :
    (j-5)/2-L=(j-5-2*L)/2 := by ring

theorem critical_quartic (L j : ℝ) (hj : j=5+2*L) :
    (5*j^2-205*j+488)/96+L*(13-j)/12=criticalQuartic L := by
  rw [hj]
  unfold criticalQuartic
  ring

theorem critical_low (l : ℕ) (hl : l ≤ 7) :
    criticalQuartic (angularIndex l) < 0 := by
  have h : (l : ℝ) ≤ 7 := by exact_mod_cast hl
  have h0 : 0 ≤ (l : ℝ) := by positivity
  have hL : 0 ≤ angularIndex l := by unfold angularIndex; positivity
  have hL' : angularIndex l ≤ 56 := by
    unfold angularIndex
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  unfold criticalQuartic
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hL')]

theorem critical_high (l : ℕ) (hl : 8 ≤ l) :
    0 < criticalQuartic (angularIndex l) := by
  have h : (8:ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h0 : 0 ≤ (l : ℝ) := by positivity
  have hL : 72 ≤ angularIndex l := by
    unfold angularIndex
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]
  unfold criticalQuartic
  nlinarith [mul_nonneg (show 0 ≤ angularIndex l by unfold angularIndex; positivity)
    (sub_nonneg.mpr hL)]

theorem maxwell_strict_comparison (L R S : ℝ) (hL : 0 < L)
    (hR : 0 < R) (hRS : R < S) : L/S^2 < L/R^2 := by
  have hS : 0 < S := hR.trans hRS
  apply (div_lt_div_iff₀ (by positivity : 0 < S^2) (by positivity : 0 < R^2)).2
  have hsq : R^2 < S^2 := by nlinarith [mul_pos (sub_pos.mpr hRS) (show 0 < S+R by positivity)]
  exact mul_lt_mul_of_pos_left hsq hL

theorem null_orbit_frequency_squared (a E L : ℝ) (ha : 0 < a) (hE : 0 < E)
    (h : E^2=L^2/a^2) : (L/(a^2*E))^2=1/a^2 := by
  have hh := h
  field_simp [ha.ne'] at hh
  field_simp [ha.ne',hE.ne']
  nlinarith


-- New: turn an exact even-power jet with bounded next-order remainder
-- into a strict local extremum, for any positive integer jet order.
theorem jet_strict_max (f : ℝ → ℝ) (b K ε : ℝ) (m : ℕ)
    (hb : b < 0) (hK : 0 ≤ K) (hε : 0 < ε)
    (h : ∀ x, |x| < ε → |f x - f 0 - b*x^(2*m)| ≤ K*x^(2*m+2)) :
    ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → f x < f 0 := by
  let δ := min ε (min 1 ((-b)/(K+1)))
  have hp : 0 < (-b)/(K+1) := div_pos (by linarith) (by linarith)
  have hd : 0 < δ := lt_min hε (lt_min (by norm_num) hp)
  refine ⟨δ, hd, ?_⟩
  intro x hx hxd
  have he : |x| < ε := hxd.trans_le (min_le_left _ _)
  have h1 : |x| < 1 := hxd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : |x| < (-b)/(K+1) := hxd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h3 : |x| *(K+1) < -b := (lt_div_iff₀ (by linarith : 0 < K+1)).1 h2
  have h4 : x^2 ≤ |x| := by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h1.le)]
  have h5 : b+K*x^2 < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hK]
  have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx
  have hpw : 0 < x^(2*m) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hx0) _
  have hm : x^(2*m)*(b+K*x^2) < 0 := mul_neg_of_pos_of_neg hpw h5
  have hr := (abs_le.mp (h x he)).2
  rw [pow_add] at hr
  nlinarith

theorem jet_strict_min (f : ℝ → ℝ) (b K ε : ℝ) (m : ℕ)
    (hb : 0 < b) (hK : 0 ≤ K) (hε : 0 < ε)
    (h : ∀ x, |x| < ε → |f x - f 0 - b*x^(2*m)| ≤ K*x^(2*m+2)) :
    ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → f 0 < f x := by
  have hg : ∀ x, |x| < ε →
      |(-f x) - (-f 0) - (-b)*x^(2*m)| ≤ K*x^(2*m+2) := by
    intro x hx
    rw [show -f x - -f 0 - -b*x^(2*m) = -(f x - f 0 - b*x^(2*m)) by ring, abs_neg]
    exact h x hx
  obtain ⟨δ,hd,hh⟩ := jet_strict_max (fun x => -f x) (-b) K ε m (by linarith) hK hε hg
  exact ⟨δ,hd,fun x hx hxd => neg_lt_neg_iff.mp (hh x hx hxd)⟩

theorem critical_local_max (f : ℝ → ℝ) (l : ℕ) (K ε : ℝ)
    (hl : l ≤ 7) (hK : 0 ≤ K) (hε : 0 < ε)
    (h : ∀ x, |x| < ε → |f x - f 0 - criticalQuartic (angularIndex l)*x^4| ≤ K*x^6) :
    ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → f x < f 0 :=
  jet_strict_max f _ K ε 2 (critical_low l hl) hK hε h

theorem critical_local_min (f : ℝ → ℝ) (l : ℕ) (K ε : ℝ)
    (hl : 8 ≤ l) (hK : 0 ≤ K) (hε : 0 < ε)
    (h : ∀ x, |x| < ε → |f x - f 0 - criticalQuartic (angularIndex l)*x^4| ≤ K*x^6) :
    ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → f 0 < f x :=
  jet_strict_min f _ K ε 2 (critical_high l hl) hK hε h
end M15.Semantic502.Angular

#print axioms M15.Semantic502.Dimension.coefficient_split
#print axioms M15.Semantic502.Dimension.coefficient_gt_two
#print axioms M15.Semantic502.Dimension.coefficient_decreases
#print axioms M15.Semantic502.Dimension.c_pos
#print axioms M15.Semantic502.Dimension.c_square
#print axioms M15.Semantic502.Dimension.c_decreases
#print axioms M15.Semantic502.Dimension.halfLength_decreases
#print axioms M15.Semantic502.Dimension.c_six_lagrange
#print axioms M15.Semantic502.Dimension.halfLength_six
#print axioms M15.Semantic502.Dimension.ell_six
#print axioms M15.Semantic502.Dimension.ell_six_modulus
#print axioms M15.Semantic502.Dimension.fit_iff
#print axioms M15.Semantic502.Dimension.fit_window
#print axioms M15.Semantic502.Dimension.compact_dimensions
#print axioms M15.Semantic502.Dimension.fit_dimensions
#print axioms M15.Semantic502.Dimension.six_unique_minimum
#print axioms M15.Semantic502.Dimension.toroidal_minimum
#print axioms M15.Semantic502.Dimension.throat_charge
#print axioms M15.Semantic502.Maxwell.median_lower
#print axioms M15.Semantic502.Maxwell.median_attains
#print axioms M15.Semantic502.Maxwell.median_minimum
#print axioms M15.Semantic502.Maxwell.shift_allowable_iff
#print axioms M15.Semantic502.Maxwell.pair_shift
#print axioms M15.Semantic502.Maxwell.pair_abs_bound
#print axioms M15.Semantic502.Maxwell.maxwell_lift_iff
#print axioms M15.Semantic502.Maxwell.cos_iff_in_chamber
#print axioms M15.Semantic502.Maxwell.maxwell_cos_iff
#print axioms M15.Semantic502.Maxwell.maxwell_conformal_iff
#print axioms M15.Semantic502.Maxwell.positive_path_in_chamber
#print axioms M15.Semantic502.Maxwell.maxwell_path_necessity
#print axioms M15.Semantic502.Maxwell.radial_path_sufficient
#print axioms M15.Semantic502.Maxwell.connected_phase_chamber_iff
#print axioms M15.Semantic502.Maxwell.diagonal_quadratic_iff
#print axioms M15.Semantic502.Reflection.reflect_twice
#print axioms M15.Semantic502.Reflection.preserves_conformal
#print axioms M15.Semantic502.Reflection.determinant_reflection
#print axioms M15.Semantic502.Reflection.coherent_lift
#print axioms M15.Semantic502.Reflection.trace_tangent
#print axioms M15.Semantic502.Reflection.tangent_twice
#print axioms M15.Semantic502.Reflection.trace_square_tangent
#print axioms M15.Semantic502.Reflection.moduli_metric_invariant
#print axioms M15.Semantic502.Reflection.volume_shape_decomposition
#print axioms M15.Semantic502.Angular.scalar_quadratic
#print axioms M15.Semantic502.Angular.critical_quartic
#print axioms M15.Semantic502.Angular.critical_low
#print axioms M15.Semantic502.Angular.critical_high
#print axioms M15.Semantic502.Angular.maxwell_strict_comparison
#print axioms M15.Semantic502.Angular.null_orbit_frequency_squared
#print axioms M15.Semantic502.Angular.jet_strict_max
#print axioms M15.Semantic502.Angular.jet_strict_min
#print axioms M15.Semantic502.Angular.critical_local_max
#print axioms M15.Semantic502.Angular.critical_local_min
