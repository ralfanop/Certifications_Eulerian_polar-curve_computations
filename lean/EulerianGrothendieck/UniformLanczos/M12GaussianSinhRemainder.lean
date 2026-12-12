import UniformLanczos.M12GaussianSinhSeries

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset
open UniformLanczos.M12GaussianSinhSeries
namespace UniformLanczos.M12GaussianSinhRemainder

def sinhJet (x : ℝ) : ℝ := x^2/6+x^4/120+x^6/5040

/-- Bound the genuine infinite tail, not a polynomial approximation
with a presumed remainder. -/
theorem sinh_remainder_eighth : ∃ K : ℝ, 0<K ∧
    ∀ x : ℝ, |x|≤1 → |sinhCore x-1-sinhJet x|≤K*|x|^8 := by
  let a : ℕ → ℝ := fun n => 1/((2*(n+4)+1).factorial:ℝ)
  have hs : Summable a := by
    have hi : Function.Injective (fun n : ℕ => 2*(n+4)+1) := by
      intro i j hij
      change 2*(i+4)+1 = 2*(j+4)+1 at hij
      omega
    have h := (Real.summable_pow_div_factorial 1).comp_injective hi
    simpa [a,Function.comp_def] using h
  have ha (n : ℕ) : 0≤a n := by dsimp [a]; positivity
  let K := 1+∑' n, a n
  have hnon : 0 ≤ ∑' n : ℕ, a n := tsum_nonneg ha
  have hK : 0<K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro x hx
  let f : ℕ → ℝ := fun n => x^(2*n)/((2*n+1).factorial:ℝ)
  have hsum : Summable f := (sinh_core_hasSum x).summable
  have hsplit := hsum.sum_add_tsum_nat_add 4
  have hhead : (∑ n ∈ range 4, f n)=1+sinhJet x := by
    norm_num [Finset.sum_range_succ,f,sinhJet] <;> ring
  have htail : sinhCore x-1-sinhJet x=∑' n : ℕ, f (n+4) := by
    rw [sinh_core_tsum]
    change (∑' n, f n)-1-sinhJet x=_
    rw [hhead] at hsplit
    linarith
  have hmajor (n : ℕ) : |f (n+4)|≤|x|^8*a n := by
    dsimp [f,a]
    rw [abs_div,abs_of_nonneg (by positivity : 0≤((2*(n+4)+1).factorial:ℝ)),abs_pow]
    have hp : |x|^(2*n)≤1 := pow_le_one₀ (abs_nonneg _) hx
    have hpow : |x|^(2*(n+4)) ≤ |x|^8 := by
      rw [show 2*(n+4)=8+2*n by omega,pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity : 0≤|x|^8)
    calc
      _ ≤ |x|^8/((2*(n+4)+1).factorial:ℝ) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hmaj := hs.mul_left (|x|^8)
  have hnorm := Summable.of_nonneg_of_le (fun n => abs_nonneg (f (n+4))) hmajor hmaj
  rw [htail]
  calc
    _ ≤ ∑' n, |f (n+4)| := by
      have hn : Summable (fun n : ℕ => ‖f (n+4)‖) := by
        simpa only [Real.norm_eq_abs] using hnorm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, |x|^8*a n := hnorm.tsum_le_tsum hmajor hmaj
    _ = |x|^8*(∑' n,a n) := tsum_mul_left
    _ ≤ K*|x|^8 := by dsimp [K]; nlinarith [pow_nonneg (abs_nonneg x) 8]

end UniformLanczos.M12GaussianSinhRemainder
#print axioms UniformLanczos.M12GaussianSinhRemainder.sinh_remainder_eighth
