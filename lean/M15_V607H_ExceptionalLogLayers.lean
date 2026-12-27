import M15_V607H_ExceptionalRadial
import M15_V607B_HalfLog

/-! Correct exceptional hierarchy in inverse logarithms:
the j-th radial layer starts at degree 2(j+1), not degree zero. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

theorem exceptional_endpoint_log_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (d : ∀ x : ℝ, RayData k n (1/2) 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hd : ∀ᶠ x in atTop, (d x).R ≤ x) (j : ℕ) :
    Tendsto (fun x : ℝ => (Real.log ((scaledGenerator k hk.le n).distance x):ℂ)^(2*(j+1))*
        (d x).radialProfileCoefficient x j x) atTop
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^(2*(j+1))*(halfBeta k n)^(j+1)*universalRadialCoefficient j 1)) := by
  obtain ⟨T,hT,H,hH,h⟩ := exceptional_independent_endpoint hk hn
  let A := (halfBeta k n)^(j+1)*universalRadialCoefficient j 1
  have hs : Tendsto (fun x : ℝ => (x:ℂ)^(2*(j+1))*(d x).radialProfileCoefficient x j x-A)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (H j)
    simp only [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hd,eventually_ge_atTop T] with x hx' hx
    simpa only [div_eq_mul_inv,A] using h x hx (d x) hx' j
  have hs' := hs.add (tendsto_const_nhds (x:=A))
  simp only [sub_add_cancel,zero_add] at hs'
  have hlog := Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator hk hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at hlog
  have hh := (hlog.pow (2*(j+1))).mul hs'
  rw [show (2*(n:ℂ)*(k:ℂ))^(2*(j+1)) * (halfBeta k n)^(j+1)*universalRadialCoefficient j 1 = (2*(n:ℂ)*(k:ℂ))^(2*(j+1))*A by unfold A; ring]
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' : (x:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans_le hx).ne'
  rw [div_pow,div_mul_eq_mul_div]
  field_simp [pow_ne_zero _ hx',hx'] <;> ring

theorem exceptional_log_germ_leading_ne {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 1<n) :
    (2*(n:ℂ)*(k:ℂ))^2 * halfBeta k n ≠ 0 := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hn') (by exact_mod_cast hk.ne')))
    (germCoefficient_half_two k n ▸ germCoefficient_half_two_ne hk hn)

end M15.Normalized.ComplexGeometry
