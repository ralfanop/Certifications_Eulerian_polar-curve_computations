import M15_V607G_IndependentRadial
import M15_V607F_LogEnvelope

/-! Explicit frequency-independent constant and first inverse-logarithmic
coefficients, on every stabilized radial layer of the actual real ray. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem inversePower_first (a b : ℂ) (j : ℕ) :
    Tendsto (fun x : ℝ => (x:ℂ)*((a+b*(x:ℂ)⁻¹)^(j+1)-a^(j+1)))
      atTop (𝓝 ((j+1:ℕ)*a^j*b)) := by
  have hd : HasDerivAt (fun z : ℂ => (a+b*z)^(j+1)) ((j+1:ℕ)*a^j*b) 0 := by
    have h := ((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).const_mul b)).pow (j+1)
    simpa only [id_eq,mul_zero,add_zero,zero_add,mul_one,Nat.add_sub_cancel] using h
  have he : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
      simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using h
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact inv_ne_zero (by exact_mod_cast (zero_lt_one.trans_le hx).ne')
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).comp he).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp [Function.comp_def,slope_def_module,smul_eq_mul]

theorem actual_independent_inverse_log_coefficients {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ (d : ∀ x : ℝ, RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ))),
        (∀ᶠ x in atTop, (d x).R ≤ x) →
        ∀ j : ℕ, Tendsto (fun x : ℝ =>
          (Real.log ((scaledGenerator k hk.le n).distance x):ℂ)*
            ((d x).radialProfileCoefficient x j x-a 0^(j+1)*universalRadialCoefficient j 1))
          atTop (𝓝 ((2*(n:ℂ)*(k:ℂ))*(((j+1:ℕ)*a 0^j*a 1)*universalRadialCoefficient j 1))) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,T,hT,H,hH,h⟩ := actual_independent_radial_endpoint hk hn c
  refine ⟨a,ha,fun d hd j => ?_⟩
  let A := fun x : ℝ => (a 0+a 1*(x:ℂ)⁻¹)^(j+1)*universalRadialCoefficient j 1
  have hsmall : Tendsto (fun x : ℝ => (x:ℂ)*((d x).radialProfileCoefficient x j x-A x))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (H j)
    simp only [mul_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hd,eventually_ge_atTop T] with x hx' hx
    have hx0 := zero_lt_one.trans_le (hT.trans hx)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx0.le]
    refine (mul_le_mul_of_nonneg_left (h x hx (d x) hx' j) hx0.le).trans_eq ?_
    field_simp [hx0.ne'] <;> ring
  have hfirst := (inversePower_first (a 0) (a 1) j).mul_const (universalRadialCoefficient j 1)
  have hfull : Tendsto (fun x : ℝ => (x:ℂ)*((d x).radialProfileCoefficient x j x-
    a 0^(j+1)*universalRadialCoefficient j 1)) atTop
    (𝓝 (((j+1:ℕ)*a 0^j*a 1)*universalRadialCoefficient j 1)) := by
    have hh := hsmall.add hfirst
    simp only [zero_add] at hh
    apply hh.congr
    intro x
    unfold A
    ring
  have hlog := Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator hk hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at hlog
  apply (hlog.mul hfull).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hx).ne'
  field_simp [hx'] <;> ring

end M15.Normalized.ComplexGeometry
