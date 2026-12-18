import Mathlib
import Manuscript17.Dec16ResidualRotation
noncomputable section
namespace Manuscript17.Thm84DominatingEnvelope
open Real Set
open Manuscript17.Dec16ResidualRotation
/-! The local dominating envelope for the actual rotated angular
derivative in Theorem 8.4. The radius is bounded away from zero on
each compact interior p-neighborhood; the singular endpoint is not
included in this differentiation argument. -/
theorem radius_uniform_lower (δ p e : ℝ) (hδ : 0 < δ) (hp : δ ≤ p) (hp' : p ≤ 1) :
    0 < Real.sqrt δ ∧ Real.sqrt δ ≤ radius p e :=
  ⟨Real.sqrt_pos.2 hδ, (Real.sqrt_le_sqrt hp).trans (radius_lower p e hp')⟩

theorem radius_derivative_uniform_bound (δ p e : ℝ)
    (hδ : 0 < δ) (hp : δ ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    0 ≤ dr p e ∧ dr p e ≤ 1/(2*Real.sqrt δ) := by
  have h := radius_uniform_lower δ p e hδ hp hp'
  have hp0 := hδ.trans_le hp
  have hr : 0 < radius p e := h.1.trans_le h.2
  constructor
  · exact radius_derivative_nonneg p e hp0 hp' he he'
  · unfold dr
    calc
      _ ≤ 1/(2*radius p e) := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg e]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [h.2])

theorem gamma_derivative_uniform_bound (δ p e : ℝ)
    (hδ : 0 < δ) (hp : δ ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    0 ≤ dg p e ∧ dg p e ≤ 2/δ^2 := by
  have hR := hp.trans (R_ge_p p e hp')
  have hR0 := hδ.trans_le hR
  have he2 : e^2 ≤ 1 := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  unfold dg
  constructor
  · positivity
  · calc
      _ ≤ 2/(R p e)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hδ.le hR 2)

theorem gamma_absolute_uniform_bound (δ p e : ℝ)
    (hδ : 0 < δ) (hp : δ ≤ p) (hp' : p ≤ 1) : |gamma p e| ≤ 1 :=
  abs_le.mpr (gamma_range p e (hδ.trans_le hp) hp')

theorem rotated_derivative_envelope (δ p e U1 V1 V B C D : ℝ)
    (hδ : 0 < δ) (hp : δ ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hU : |U1| ≤ B) (hV : |V1| ≤ C) (hW : |V| ≤ D) :
    |dr p e*(U1+gamma p e*V1)+dg p e*V| ≤
      (B+C)/(2*Real.sqrt δ)+(2/δ^2)*D := by
  have hrad := radius_derivative_uniform_bound δ p e hδ hp hp' he he'
  have hgam := gamma_derivative_uniform_bound δ p e hδ hp hp' he he'
  have hgc := gamma_absolute_uniform_bound δ p e hδ hp hp'
  have hB : 0 ≤ B := (abs_nonneg _).trans hU
  have hC : 0 ≤ C := (abs_nonneg _).trans hV
  have hD : 0 ≤ D := (abs_nonneg _).trans hW
  have h1 : |U1+gamma p e*V1| ≤ B+C := by
    calc
      _ ≤ |U1| +|gamma p e*V1| := abs_add_le _ _
      _ = |U1| +|gamma p e| * |V1| := by rw [abs_mul]
      _ ≤ B+1*C := add_le_add hU (mul_le_mul hgc hV (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ |dr p e*(U1+gamma p e*V1)| +|dg p e*V| := abs_add_le _ _
    _ = dr p e*|U1+gamma p e*V1| +dg p e*|V| := by rw [abs_mul,abs_mul,abs_of_nonneg hrad.1,abs_of_nonneg hgam.1]
    _ ≤ (1/(2*Real.sqrt δ))*(B+C)+(2/δ^2)*D :=
      add_le_add (mul_le_mul hrad.2 h1 (abs_nonneg _) (by positivity))
        (mul_le_mul hgam.2 hW (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem local_rotated_envelope (p q e : ℝ) (hp : 0 < p)
    (hq : q ∈ Ioo (p/2) 1) (he : e ∈ Icc (0:ℝ) 1)
    (U1 V1 V : ℝ → ℝ) (B C D : ℝ)
    (hU : ∀ r ∈ Icc (Real.sqrt (p/2)) 1, |U1 r| ≤ B)
    (hV : ∀ r ∈ Icc (Real.sqrt (p/2)) 1, |V1 r| ≤ C)
    (hW : ∀ r ∈ Icc (Real.sqrt (p/2)) 1, |V r| ≤ D) :
    |dr q e*(U1 (radius q e)+gamma q e*V1 (radius q e))+dg q e*V (radius q e)| ≤
      (B+C)/(2*Real.sqrt (p/2))+(2/(p/2)^2)*D := by
  have hr : radius q e ∈ Icc (Real.sqrt (p/2)) 1 :=
    ⟨(radius_uniform_lower (p/2) q e (by positivity) hq.1.le hq.2.le).2,
      radius_le_one q e hq.2.le he.1 he.2⟩
  exact rotated_derivative_envelope (p/2) q e _ _ _ B C D (by positivity) hq.1.le hq.2.le he.1 he.2
    (hU _ hr) (hV _ hr) (hW _ hr)

/-- Recover the derivative in the Fourier coordinate x, not merely p. -/
theorem x_coordinate_derivative (F : ℝ → ℝ) (x d : ℝ)
    (hd : HasDerivAt F d ((1+x)/2)) :
    HasDerivAt (fun y => F ((1+y)/2)) (d/2) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).div_const 2
  convert hd.comp x h using 1 <;> first | rfl | (simp [Function.comp_def,id_eq] <;> ring)

theorem x_coordinate_derivative_positive (F : ℝ → ℝ) (x d : ℝ)
    (hd : HasDerivAt F d ((1+x)/2)) (h : 0 < d) :
    0 < deriv (fun y => F ((1+y)/2)) x := by
  rw [(x_coordinate_derivative F x d hd).deriv]
  positivity

#print axioms radius_uniform_lower
#print axioms radius_derivative_uniform_bound
#print axioms gamma_derivative_uniform_bound
#print axioms gamma_absolute_uniform_bound
#print axioms rotated_derivative_envelope
#print axioms local_rotated_envelope
#print axioms x_coordinate_derivative
#print axioms x_coordinate_derivative_positive
end Manuscript17.Thm84DominatingEnvelope
