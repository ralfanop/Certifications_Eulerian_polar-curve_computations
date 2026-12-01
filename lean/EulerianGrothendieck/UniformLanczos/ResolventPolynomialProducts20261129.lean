import UniformLanczos.Rate516Stability

noncomputable section
open UniformLanczos.Rate514
namespace UniformLanczos.ResolventPolynomialProducts20261129

def C (c : ℝ) (p : ℕ) : ℝ :=
    Real.exp c * ((p+2).factorial:ℝ)/c^(p+2)

theorem weighted_exp_bound (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (p : ℕ) :
    (1+x)^p*Real.exp (-c*x) ≤ C c p*((1+x)^2)⁻¹ := by
  have hpos : 0 < (1+x:ℝ) := by linarith
  have hf : 0 < ((p+2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (p+2)
  have h := Real.pow_div_factorial_le_exp (c*(1+x)) (by positivity) (p+2)
  have h' : (c*(1+x))^(p+2) ≤ Real.exp (c*(1+x))*((p+2).factorial:ℝ) :=
    (div_le_iff₀ hf).1 h
  have hh := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (-c*x))
  rw [mul_pow] at hh
  have he : Real.exp (c*(1+x))*Real.exp (-c*x) = Real.exp c := by
    rw [← Real.exp_add]; congr 1; ring
  have hh' : c^(p+2)*((1+x)^p*Real.exp (-c*x))*((1+x)^2)
       ≤ Real.exp c*((p+2).factorial:ℝ) := by
    calc
      _ = c^(p+2)*(1+x)^(p+2)*Real.exp (-c*x) := by rw [pow_add]; ring
      _ ≤ (Real.exp (c*(1+x))*((p+2).factorial:ℝ))*Real.exp (-c*x) := hh
      _ = _ := by rw [mul_right_comm,he]
  unfold C
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1+x)^2)).2
  apply (le_div_iff₀ (by positivity : 0 < c^(p+2))).2
  convert hh' using 1 <;> ring

/-- Two independently centred localized factors. The second factor
is bounded by one; no dependence on the second centre is introduced. -/
theorem two_center_bound (c : ℝ) (hc : 0 < c) (p : ℕ) (j k m : ℤ) :
    (1+|(m:ℝ)-j|)^p*Real.exp (-c*(|(m:ℝ)-j|+|(m:ℝ)-k|)) ≤
      C c p*((1+|(m:ℝ)-j|)^2)⁻¹ := by
  have h : -c*(|(m:ℝ)-j|+|(m:ℝ)-k|) ≤ -c*|(m:ℝ)-j| := by
    nlinarith [mul_nonneg hc.le (abs_nonneg ((m:ℝ)-k))]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)).trans
    (weighted_exp_bound c _ hc (abs_nonneg _) p)

theorem weighted_product_summable (c : ℝ) (hc : 0 < c) (p : ℕ) (j k : ℤ) :
    Summable (fun m : ℤ => (1+|(m:ℝ)-j|)^p*
      Real.exp (-c*(|(m:ℝ)-j|+|(m:ℝ)-k|))) := by
  let g : ℤ → ℝ := fun n => ((1+1*|(n:ℝ)|)^2)⁻¹
  have hg : Summable g := summable_profile one_pos le_rfl
  have hgs : Summable (fun m : ℤ => C c p*g (m-j)) :=
    ((Equiv.subRight j).summable_iff.mpr hg).mul_left _
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ hgs
  intro m
  have h := two_center_bound c hc p j k m
  simpa only [g,Int.cast_sub,one_mul] using h

end UniformLanczos.ResolventPolynomialProducts20261129
#print axioms UniformLanczos.ResolventPolynomialProducts20261129.weighted_exp_bound
#print axioms UniformLanczos.ResolventPolynomialProducts20261129.two_center_bound
#print axioms UniformLanczos.ResolventPolynomialProducts20261129.weighted_product_summable
