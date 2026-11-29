import PrivateApex.DeficitRatioCoefficients
import PrivateApex.QuantSlopes
import Mathlib.Analysis.SpecificLimits.Basic

/-! Manuscript 15, 29 November 2026, EQ263 edition. Exact transport of
the previously certified slope and angular expansions to the single
radical normalisation 432. No assertion of Conjecture 7.12. -/

noncomputable section
open Real Finset Filter
open scoped Topology
namespace PrivateApex.Normalisation432

theorem odd_base : (216 : ℝ) / π = 432 / (2 * π) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem even_base : (864 : ℝ) / π = 432 * (2 / π) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem odd_arg (x : ℝ) : (216 : ℝ) / (π*x) = 432 / (2*π*x) := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx, Real.pi_ne_zero] <;> ring

theorem even_arg (x : ℝ) : (864 : ℝ) / (π*x) = 432/x * (2/π) := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx, Real.pi_ne_zero] <;> ring

theorem odd_gaussian_arg (x : ℝ) :
    (216 : ℝ)*x^2/(π*(x+2)^3) = 432*x^2/(2*π*(x+2)^3) := by
  by_cases hx : x+2 = 0
  · simp [hx]
  · field_simp [hx,Real.pi_ne_zero] <;> ring

theorem even_gaussian_arg (x : ℝ) :
    (864 : ℝ)*x^2/(π*(x+2)^3) = 432*(2/π)*x^2/(x+2)^3 := by
  by_cases hx : x+2 = 0
  · simp [hx]
  · field_simp [hx,Real.pi_ne_zero] <;> ring

theorem odd_angle_factor (x : ℝ) :
    2 * √(216 / (π*x)) = √(432/x * (2/π)) := by
  rw [← even_arg, sqrt_864] <;> rfl

theorem even_angle_factor (x : ℝ) :
    2 * √(864 / (π*x)) = √(4*432/x * (2/π)) := by
  rw [show (4*432/x*(2/π):ℝ)=4*(864/(π*x)) by
      rw [even_arg]
      ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem odd_inverse_arg (x : ℝ) : π*x/216 = 2*π*x/432 := by ring

theorem even_inverse_arg (x : ℝ) : π*x/864 = π*x/(432*2) := by ring

theorem odd_cycloidal (x : ℝ) : 432/(2*π*x) = (432/4)*(2/π)/x := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx, Real.pi_ne_zero] <;> ring

theorem even_cycloidal (x : ℝ) : 432/x*(2/π) = 432*(2/π)/x := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx, Real.pi_ne_zero] <;> ring

theorem ratio432 : √(432*(2/π)) / √(432/(2*π)) = 2 := by
  have hp : 0 < (432:ℝ)/(2*π) := by positivity
  rw [show (432*(2/π):ℝ)=4*(432/(2*π)) by
      field_simp [Real.pi_ne_zero] <;> ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp)] <;> ring

theorem slope_ratio_limit432 :
    Tendsto (fun m : ℕ => ((slopeQ (2*m) : ℚ) : ℝ) /
      ((slopeQ (2*m+1) : ℚ) : ℝ)) atTop
      (𝓝 (√(432*(2/π)) / √(432/(2*π)))) := by
  rw [ratio432]
  have hN : Tendsto (fun m : ℕ => ((2*m+1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
    · intro m
      exact_mod_cast (show m ≤ 2*m+1 by omega)
    · exact tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => (1:ℝ)/(((2*m+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 hN)
  have h3 : Tendsto (fun m : ℕ => (9:ℝ)/(((2*m+1 : ℕ) : ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 hN)
  have ht : Tendsto (fun m : ℕ => 2 + 1/(((2*m+1 : ℕ) : ℝ)+1) -
      9/(((2*m+1 : ℕ) : ℝ)+3)) atTop (𝓝 2) := by
    simpa only [add_zero,sub_zero] using (tendsto_const_nhds (x := (2:ℝ))).add h1 |>.sub h3
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  rw [slope_ratio_even_exact hm]
  have h1 : (0:ℝ) < ((2*m+1 : ℕ):ℝ)+1 := by positivity
  have h3 : (0:ℝ) < ((2*m+1 : ℕ):ℝ)+3 := by positivity
  field_simp [ne_of_gt h1,ne_of_gt h3] <;> ring

theorem Ac_all_orders432 (j : ℕ) :
    Ac j = ∑ k ∈ range (j+1), (angQ dC j k : ℝ)*(432/(2*π))^k := by
  simp only [Ac,angR,odd_base]

theorem Bc_all_orders432 (j : ℕ) :
    Bc j = ∑ k ∈ range (j+1), (angQ eC j k : ℝ)*(432*(2/π))^k := by
  simp only [Bc,angR,even_base]

theorem odd_slope_all_orders_432 (p : ℕ) : ∃ K : ℝ, ∀ j : ℕ, 1 ≤ j →
    |((slopeQ (2 * j + 1) : ℚ) : ℝ) - √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ∑ i ∈ range p, (dC i : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      K * √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) / ((2 * j + 2 : ℕ) : ℝ) ^ p := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using odd_slope_all_orders p

theorem even_slope_all_orders_432 (p : ℕ) : ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
    |((slopeQ (2 * m) : ℚ) : ℝ) - √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, (eC i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      K * √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) / ((2 * m + 1 : ℕ) : ℝ) ^ p := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using even_slope_all_orders p

theorem odd_angle_all_orders_432 (p : ℕ) : ∃ K : ℝ, ∀ j : ℕ, 1 ≤ j →
    |(π - realApexAngle j) - √(432 / ((2 * j + 2 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, angR (432 / (2 * π)) dC i / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      K * (√(432 / ((2 * j + 2 : ℕ) : ℝ) * (2 / π))) / ((2 * j + 2 : ℕ) : ℝ) ^ p := by
  have h := odd_angle_all_orders p
  simp only [odd_angle_factor, odd_base] at h
  exact h

theorem even_angle_all_orders_432 (p : ℕ) : ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
    |(π - virtualApexAngle m) - √(4 * 432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, angR (432 * (2 / π)) eC i / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      K * (√(4 * 432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π))) / ((2 * m + 1 : ℕ) : ℝ) ^ p := by
  have h := even_angle_all_orders p
  simp only [even_angle_factor, even_base] at h
  exact h

theorem odd_angle_eighth_order_432 : ∃ K : ℝ, ∀ j : ℕ, 1 ≤ j →
    |(π - realApexAngle j) - √(432 / ((2 * j + 2 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range 9, (∑ k ∈ range (i + 1), (oddAngTab i k : ℝ) * (432 / (2 * π)) ^ k) /
          ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      K * (√(432 / ((2 * j + 2 : ℕ) : ℝ) * (2 / π))) / ((2 * j + 2 : ℕ) : ℝ) ^ 9 := by
  have h := odd_angle_eighth_order
  simp only [odd_angle_factor, odd_base] at h
  exact h

theorem even_angle_eighth_order_432 : ∃ K : ℝ, ∀ m : ℕ, 2 ≤ m →
    |(π - virtualApexAngle m) - √(4 * 432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range 9, (∑ k ∈ range (i + 1), (evenAngTab i k : ℝ) * (432 * (2 / π)) ^ k) /
          ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      K * (√(4 * 432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π))) / ((2 * m + 1 : ℕ) : ℝ) ^ 9 := by
  have h := even_angle_eighth_order
  simp only [even_angle_factor, even_base] at h
  exact h

theorem odd_slope_explicit_432 {p : ℕ} (hp : p ≤ 7) {j : ℕ} (hj : 1 ≤ j) :
    |((slopeQ (2 * j + 1) : ℚ) : ℝ) - √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ∑ i ∈ range p, (dC i : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ((oddK p : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ p +
          (lapT p : ℝ) * exp (-(((2 * j + 2 : ℕ) : ℝ) / 12))) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using odd_slope_explicit hp hj

theorem even_slope_explicit_432 {p : ℕ} (hp : p ≤ 7) {m : ℕ} (hm : 2 ≤ m) :
    |((slopeQ (2 * m) : ℚ) : ℝ) - √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, (eC i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ((evenK p : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ p +
          (lapT p : ℝ) * exp (-(((2 * m + 1 : ℕ) : ℝ) / 12))) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using even_slope_explicit hp hm

theorem odd_slope_remainder_432 {p : ℕ} (hp : p ≤ 7) {j : ℕ} (hj : 1 ≤ j) :
    |((slopeQ (2 * j + 1) : ℚ) : ℝ) - √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ∑ i ∈ range p, (dC i : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ((oddKtab p : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ p +
          (lapTtab p : ℝ) * exp (-(((2 * j + 2 : ℕ) : ℝ) / 12))) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using odd_slope_remainder hp hj

theorem even_slope_remainder_432 {p : ℕ} (hp : p ≤ 7) {m : ℕ} (hm : 2 ≤ m) :
    |((slopeQ (2 * m) : ℚ) : ℝ) - √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, (eC i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ((evenKtab p : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ p +
          (lapTtab p : ℝ) * exp (-(((2 * m + 1 : ℕ) : ℝ) / 12))) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using even_slope_remainder hp hm

theorem odd_slope_remainder_power_432 {p : ℕ} (hp : p ≤ 7) {j : ℕ} (hj : 1 ≤ j) :
    |((slopeQ (2 * j + 1) : ℚ) : ℝ) - √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ∑ i ∈ range p, (dC i : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        (((oddKtab p : ℝ) + (lapTtab p : ℝ) * ((p.factorial : ℝ) * 12 ^ p)) /
          ((2 * j + 2 : ℕ) : ℝ) ^ p) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using odd_slope_remainder_power hp hj

theorem even_slope_remainder_power_432 {p : ℕ} (hp : p ≤ 7) {m : ℕ} (hm : 2 ≤ m) :
    |((slopeQ (2 * m) : ℚ) : ℝ) - √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, (eC i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        (((evenKtab p : ℝ) + (lapTtab p : ℝ) * ((p.factorial : ℝ) * 12 ^ p)) /
          ((2 * m + 1 : ℕ) : ℝ) ^ p) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using even_slope_remainder_power hp hm

theorem odd_slope_remainder_large_432 {p : ℕ} (hp : p ≤ 7) {j : ℕ} (hj : 499 ≤ j) :
    |((slopeQ (2 * j + 1) : ℚ) : ℝ) - √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        ∑ i ∈ range p, (dC i : ℝ) / ((2 * j + 2 : ℕ) : ℝ) ^ i| ≤
      √(432 / (2 * π * ((2 * j + 2 : ℕ) : ℝ))) *
        (((oddKtab p : ℝ) + 1) / ((2 * j + 2 : ℕ) : ℝ) ^ p) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using odd_slope_remainder_large hp hj

theorem even_slope_remainder_large_432 {p : ℕ} (hp : p ≤ 7) {m : ℕ} (hm : 500 ≤ m) :
    |((slopeQ (2 * m) : ℚ) : ℝ) - √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        ∑ i ∈ range p, (eC i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
      √(432 / ((2 * m + 1 : ℕ) : ℝ) * (2 / π)) *
        (((evenKtab p : ℝ) + 1) / ((2 * m + 1 : ℕ) : ℝ) ^ p) := by
  simpa only [← odd_arg, ← even_arg, ← odd_base, ← even_base] using even_slope_remainder_large hp hm

theorem Ac_one_432 : Ac 1 = -15/4 - (1/6)*(432/π) := by
  rw [Ac_one]
  ring

theorem Bc_one_432 : Bc 1 = -33/4 - (2/3)*(432/π) := by
  rw [Bc_one]
  ring

theorem Ac_two_432 : Ac 2 = 1829/160 + (15/8)*(432/π) + (1/20)*(432/π)^2 := by
  rw [Ac_two]
  ring

theorem Bc_two_432 : Bc 2 = 7589/160 + (33/2)*(432/π) + (4/5)*(432/π)^2 := by
  rw [Bc_two]
  ring

theorem deficitRatioEvenC_two_432 : deficitRatioEvenC 2 = 26+(139/6)*(432/π)+(4/3)*(432/π)^2 := by
  rw [deficitRatioEvenC_two]
  ring

theorem deficitRatioOddC_two_432 : deficitRatioOddC 2 = 60+(155/6)*(432/π)+(4/3)*(432/π)^2 := by
  rw [deficitRatioOddC_two]
  ring

theorem deficitRatioEvenC_three_432 : deficitRatioEvenC 3 = -(80+(34711/120)*(432/π)+(2332/45)*(432/π)^2+(89/45)*(432/π)^3) := by
  rw [deficitRatioEvenC_three]
  ring

theorem deficitRatioOddC_three_432 : deficitRatioOddC 3 = -(1656/5+(15377/40)*(432/π)+(508/9)*(432/π)^2+(89/45)*(432/π)^3) := by
  rw [deficitRatioOddC_three]
  ring

theorem deficitRatioEvenC_four_432 : deficitRatioEvenC 4 = 242+(1062791/400)*(432/π)+(5366/5)*(432/π)^2+(205439/1890)*(432/π)^3+(5911/1890)*(432/π)^4 := by
  rw [deficitRatioEvenC_four]
  ring

theorem deficitRatioOddC_four_432 : deficitRatioOddC 4 = 43776/25+(1750051/400)*(432/π)+(19832/15)*(432/π)^2+(44351/378)*(432/π)^3+(5911/1890)*(432/π)^4 := by
  rw [deficitRatioOddC_four]
  ring

end PrivateApex.Normalisation432

#print axioms PrivateApex.Normalisation432.odd_base
#print axioms PrivateApex.Normalisation432.even_base
#print axioms PrivateApex.Normalisation432.odd_arg
#print axioms PrivateApex.Normalisation432.even_arg
#print axioms PrivateApex.Normalisation432.odd_gaussian_arg
#print axioms PrivateApex.Normalisation432.even_gaussian_arg
#print axioms PrivateApex.Normalisation432.odd_angle_factor
#print axioms PrivateApex.Normalisation432.even_angle_factor
#print axioms PrivateApex.Normalisation432.odd_inverse_arg
#print axioms PrivateApex.Normalisation432.even_inverse_arg
#print axioms PrivateApex.Normalisation432.odd_cycloidal
#print axioms PrivateApex.Normalisation432.even_cycloidal
#print axioms PrivateApex.Normalisation432.ratio432
#print axioms PrivateApex.Normalisation432.slope_ratio_limit432
#print axioms PrivateApex.Normalisation432.Ac_all_orders432
#print axioms PrivateApex.Normalisation432.Bc_all_orders432
#print axioms PrivateApex.Normalisation432.odd_slope_all_orders_432
#print axioms PrivateApex.Normalisation432.even_slope_all_orders_432
#print axioms PrivateApex.Normalisation432.odd_angle_all_orders_432
#print axioms PrivateApex.Normalisation432.even_angle_all_orders_432
#print axioms PrivateApex.Normalisation432.odd_angle_eighth_order_432
#print axioms PrivateApex.Normalisation432.even_angle_eighth_order_432
#print axioms PrivateApex.Normalisation432.odd_slope_explicit_432
#print axioms PrivateApex.Normalisation432.even_slope_explicit_432
#print axioms PrivateApex.Normalisation432.odd_slope_remainder_432
#print axioms PrivateApex.Normalisation432.even_slope_remainder_432
#print axioms PrivateApex.Normalisation432.odd_slope_remainder_power_432
#print axioms PrivateApex.Normalisation432.even_slope_remainder_power_432
#print axioms PrivateApex.Normalisation432.odd_slope_remainder_large_432
#print axioms PrivateApex.Normalisation432.even_slope_remainder_large_432
#print axioms PrivateApex.Normalisation432.Ac_one_432
#print axioms PrivateApex.Normalisation432.Bc_one_432
#print axioms PrivateApex.Normalisation432.Ac_two_432
#print axioms PrivateApex.Normalisation432.Bc_two_432
#print axioms PrivateApex.Normalisation432.deficitRatioEvenC_two_432
#print axioms PrivateApex.Normalisation432.deficitRatioOddC_two_432
#print axioms PrivateApex.Normalisation432.deficitRatioEvenC_three_432
#print axioms PrivateApex.Normalisation432.deficitRatioOddC_three_432
#print axioms PrivateApex.Normalisation432.deficitRatioEvenC_four_432
#print axioms PrivateApex.Normalisation432.deficitRatioOddC_four_432
