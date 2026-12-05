import Mathlib
import Manuscript15.CentralSlopeGenerators
import Manuscript15.LogCoeffMajorant
import Manuscript15.InnerGaussianRemainder

noncomputable section
open Finset
open scoped PowerSeries
open Manuscript15.CentralSlopeGenerators
open Manuscript15.LogCoeffMajorant
open Manuscript15.PositivePowerTruncation
open Manuscript15.InnerGaussianRemainder

namespace Manuscript15.LiteralTruncationGenerator

def Bseries : PowerSeries ℝ := PowerSeries.mk beta
def evalMap (y : ℝ) : Polynomial ℚ →+* ℝ :=
  Polynomial.eval₂RingHom (algebraMap ℚ ℝ) y

def mappedExponent (M t : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (1/M) (PowerSeries.map (evalMap (M*t/6)) exponentSeries)

theorem lambda_beta (l : ℕ) (hl : 2 ≤ l) :
    (lam l:ℝ) = 6^l*beta l := by
  rw [lam_zeta l (by omega)]
  unfold beta zetaEven
  rw [if_pos hl]
  ring

theorem powerCoeff_series (a : ℕ → ℝ) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk a)^k) = powerCoeff a k n := by
  induction k generalizing n with
  | zero => simp [powerCoeff, PowerSeries.coeff_one, eq_comm]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i ((PowerSeries.mk a)^k) * PowerSeries.coeff j (PowerSeries.mk a)) n,
      powerCoeff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih, PowerSeries.coeff_mk]

/-- Shifting the rescaled exponential exponent by X gives the literal residual log series. -/
theorem exponent_shift (M t : ℝ) (hM : 0<M) :
    PowerSeries.X * mappedExponent M t =
      PowerSeries.C (-M) * PowerSeries.rescale t Bseries := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    simp [Bseries, beta]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    unfold Bseries mappedExponent
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
    cases n with
    | zero => simp [exponentSeries, evalMap, beta]
    | succ n =>
      simp only [exponentSeries,PowerSeries.coeff_mk,evalMap,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial, map_neg]
      rw [show (algebraMap ℚ ℝ) (lam (n+2)) = (lam (n+2):ℝ) by rfl,
        lambda_beta (n+2) (by omega)]
      rw [div_pow, div_pow, mul_pow, one_pow, pow_succ M (n+1)]
      field_simp [ne_of_gt hM]
      <;> ring

/-- Exact coefficient of the kth actual residual power after the shift in degree. -/
theorem mapped_power_coeff (M t : ℝ) (hM : 0<M) (k j : ℕ) :
    PowerSeries.coeff j ((mappedExponent M t)^k) =
      (-M)^k * t^(j+k) * powerCoeff beta k (j+k) := by
  have h := congrArg (fun z : PowerSeries ℝ => z^k) (exponent_shift M t hM)
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow] at h
  have hc := congrArg (PowerSeries.coeff (j+k)) h
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale] at hc
  simp only [Bseries,powerCoeff_series] at hc
  rw [hc]
  ring

/-- The exact finite coefficient formula for the literal formal exponential. -/
theorem p_finite (j : ℕ) (hj : j<30) :
    p j = ∑ k ∈ range 30, (PowerSeries.coeff k
      (PowerSeries.exp (Polynomial ℚ))) •
        PowerSeries.coeff j (exponentSeries^k) := by
  unfold p exponentialSeries
  rw [PowerSeries.coeff_subst' exponent_hasSubst]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra h
  have hk30 : 30≤k := by simpa using h
  have h0 : exponentSeries.constantCoeff=0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [exponentSeries]
  have horder := PowerSeries.le_order_pow_of_constantCoeff_eq_zero k h0
  have hz := (PowerSeries.nat_le_order_iff.mp horder) j (by omega)
  apply hk
  change _ • PowerSeries.coeff j (exponentSeries^k) = 0
  rw [hz, smul_zero]

/-- Coefficientwise evaluation of the finite exponential polynomial in the manuscript. -/
theorem p_scaled (M t : ℝ) (hM : 0<M) (j : ℕ) (hj : j<30) :
    (p j).eval₂ (algebraMap ℚ ℝ) (M*t/6)/M^j =
      ∑ k ∈ range 30, (-M)^k/(k.factorial:ℝ) *
        (powerCoeff beta k (j+k)*t^(j+k)) := by
  rw [p_finite j hj]
  change evalMap (M*t/6) _ / M^j = _
  rw [map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have h := mapped_power_coeff M t hM k j
  unfold mappedExponent at h
  rw [← map_pow, ← map_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_map] at h
  rw [div_pow,one_pow] at h
  rw [PowerSeries.coeff_exp, smul_eq_mul, map_mul]
  have he : evalMap (M*t/6) (algebraMap ℚ (Polynomial ℚ) (1/(k.factorial:ℚ))) =
      1/(k.factorial:ℝ) := by
    simp [evalMap, Polynomial.algebraMap_eq, Rat.cast_div]
  rw [he]
  calc
    (1/(k.factorial:ℝ)*evalMap (M*t/6) (PowerSeries.coeff j (exponentSeries^k)))/M^j =
        (1/(k.factorial:ℝ))*((1/M^j)*evalMap (M*t/6)
          (PowerSeries.coeff j (exponentSeries^k))) := by ring
    _ = _ := by rw [h]; ring

theorem truncPower_shift (k : ℕ) (t : ℝ) :
    truncPower beta k t =
      ∑ j ∈ range 30, powerCoeff beta k (j+k)*t^(j+k) := by
  unfold truncPower
  have h0 : beta 0=0 := by norm_num [beta]
  have h1 : beta 1=0 := by norm_num [beta]
  rw [add_comm 30 k, Finset.sum_range_add]
  have hz : (∑ n ∈ range k, powerCoeff beta k n*t^n)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hh := Finset.mem_range.mp hn
    rw [powerCoeff_low beta h0 h1 k n (by omega), zero_mul]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_comm k j]

/-- The actual inner polynomial equals the finite sum of the generator polynomials. -/
theorem truncation_generator (M t : ℝ) (hM : 0<M) :
    truncExp beta M t =
      ∑ j ∈ range 30, (p j).eval₂ (algebraMap ℚ ℝ) (M*t/6)/M^j := by
  unfold truncExp
  simp_rw [truncPower_shift, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact (p_scaled M t hM j (Finset.mem_range.mp hj)).symm

end Manuscript15.LiteralTruncationGenerator

#print axioms Manuscript15.LiteralTruncationGenerator.lambda_beta
#print axioms Manuscript15.LiteralTruncationGenerator.powerCoeff_series
#print axioms Manuscript15.LiteralTruncationGenerator.exponent_shift
#print axioms Manuscript15.LiteralTruncationGenerator.mapped_power_coeff
#print axioms Manuscript15.LiteralTruncationGenerator.p_finite
#print axioms Manuscript15.LiteralTruncationGenerator.p_scaled
#print axioms Manuscript15.LiteralTruncationGenerator.truncPower_shift
#print axioms Manuscript15.LiteralTruncationGenerator.truncation_generator
