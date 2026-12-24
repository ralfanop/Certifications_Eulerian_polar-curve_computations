import M15_Jost522_ExplicitRadius
import M15_Jost522_AstraBridge

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal
namespace M15.Jost522.Fredholm.Eulerian

theorem r_cont : Continuous r := h_cont.comp U_cont
theorem p_cont : Continuous p := continuous_iff_continuousAt.mpr fun x => (p_deriv x).continuousAt

theorem r_growth (x : ℝ) (hx : 1 ≤ x) : r 1+p 1*(x-1) ≤ r x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r_deriv t) (p_cont.intervalIntegrable 1 x)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hx (continuous_const.intervalIntegrable 1 x)
    (p_cont.intervalIntegrable 1 x) (fun t ht => p_strictMono.monotone ht.1)
  rw [he] at hm
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith

theorem r_tendsto : Tendsto r atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  have hp := (p_range 1 zero_lt_one).1
  filter_upwards [eventually_ge_atTop (max 1 (b/p 1+1))] with x hx
  have h1 := (le_max_left 1 (b/p 1+1)).trans hx
  have h2 := (le_max_right 1 (b/p 1+1)).trans hx
  have h3 : b ≤ p 1*(x-1) := by
    have hh : b/p 1 ≤ x-1 := by linarith
    have hh' := (div_le_iff₀ hp).mp hh
    linarith
  linarith [r_growth x h1,r_ge_one 1]

theorem r_abs_ratio_bound (x : ℝ) : |x|/r x ≤ max 2 (2/p 1) := by
  apply (div_le_iff₀ (r_pos x)).2
  have hh : r |x| = r x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,r_even]
  by_cases h : |x| ≤ 2
  · have hc : 2 ≤ max 2 (2/p 1) * r x :=
      calc
        2 ≤ max 2 (2/p 1) := le_max_left _ _
        _ ≤ _ := le_mul_of_one_le_right (zero_le_two.trans (le_max_left _ _)) (r_ge_one x)
    exact h.trans hc
  · have h2 : 2 ≤ |x| := le_of_lt (lt_of_not_ge h)
    have hp := (p_range 1 zero_lt_one).1
    have h3 : p 1*|x|/2 ≤ r x := by
      have hg := r_growth |x| (by linarith)
      rw [hh] at hg
      nlinarith [mul_nonneg hp.le (show 0 ≤ |x|-2 by linarith),r_ge_one 1]
    have h4 : |x| ≤ (2/p 1)*r x := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hp).2 (by linarith)
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (r_pos x).le)

theorem flux_limit : Tendsto (radialFlux r p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun x => 2*(r x)⁻¹)
  · intro x
    unfold radialFlux
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (r_pos x),div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (r_pos x).le)
    rw [abs_le]
    have hh := abs_lt.mp (p_abs_lt_one x)
    constructor <;> linarith
  · simpa using (tendsto_inv_atTop_zero.comp r_tendsto).const_mul 2

abbrev v := radialV r q
abbrev kappa := radialKappa r p
abbrev W := radialW r p q

theorem v_pos (x : ℝ) : 0 < v x := div_pos (q_pos x) (r_pos x)
theorem v_cont : Continuous v := q_cont.div r_cont (fun x => (r_pos x).ne')
theorem kappa_pos (x : ℝ) : 0 < kappa x :=
  div_pos (sub_pos.mpr (p_sq_lt_one x)) (pow_pos (r_pos x) _)
theorem kappa_cont : Continuous kappa :=
  (continuous_const.sub (p_cont.pow 2)).div (r_cont.pow 2) (fun x => pow_ne_zero _ (r_pos x).ne')
theorem W_cont : Continuous W := (continuous_const.mul v_cont).sub (continuous_const.mul kappa_cont)

theorem W_pos (x : ℝ) : 0 < W x := by
  have hcur := curvature_lower (U x)
  have hD := D_sq (U x)
  have hr := r_pos x
  have hd := D_pos (U x)
  have he : W x = (4*h (U x)*hpp (U x)-2*(D (U x))^2) /
      ((h (U x))^2*(D (U x))^4) := by
    unfold W radialW radialV radialKappa q p r
    change 0 < h (U x) at hr
    field_simp [hr.ne',hd.ne']
    ring_nf
    nlinarith [congrArg (fun z => h (U x)^3 * D (U x)^8 * z) hD]
  rw [he]
  exact div_pos (by linarith) (mul_pos (pow_pos hr _) (pow_pos hd _))

theorem W_le (x : ℝ) : W x ≤ 4*v x := by
  unfold W radialW
  linarith [kappa_pos x]

theorem v_even_abs (x : ℝ) : v |x| = v x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · simp [abs_of_nonpos hx,radialV,q_even,r_even]

theorem v_integrable : Integrable v := by
  apply q_integrable.mono' v_cont.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (v_pos x).le]
    exact div_le_self (q_pos x).le (r_ge_one x)

theorem v_moment : Integrable (fun x => v x*|x|) := by
  let C := max 2 (2/p 1)
  apply (q_integrable.const_mul C).mono' (v_cont.mul continuous_abs).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (v_pos x).le (abs_nonneg x))]
    change q x/r x*|x| ≤ C*q x
    calc
      _ = (|x|/r x)*q x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (r_abs_ratio_bound x) (q_pos x).le

theorem v_mass_small : (∫ x, v x) < 2 :=
  even_radius_mass_lt_two r p q (fun x _ => r_deriv x) (fun x _ => p_deriv x)
    (fun x _ => r_pos x) (fun x _ => (q_pos x).le) p_zero r_zero p_range flux_limit
    v_integrable.integrableOn v_even_abs

theorem density_integrable : Integrable (fun x => v x+W x) := by
  apply (v_integrable.const_mul 5).mono' (v_cont.add W_cont).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (add_nonneg (v_pos x).le (W_pos x).le)]
    linarith [W_le x]
theorem density_moment : Integrable (fun x => (v x+W x)*|x|) := by
  apply (v_moment.const_mul 5).mono' ((v_cont.add W_cont).mul continuous_abs).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (v_pos x).le (W_pos x).le) (abs_nonneg x))]
    calc
      _ ≤ (5*v x)*|x| := mul_le_mul_of_nonneg_right (by linarith [W_le x]) (abs_nonneg x)
      _ = _ := by ring

def potential : PotentialData where
  v := v
  W := W
  v_meas := v_cont.stronglyMeasurable
  W_meas := W_cont.stronglyMeasurable
  v_nonneg := fun x => (v_pos x).le
  W_nonneg := fun x => (W_pos x).le
  density_pos := fun x => add_pos (v_pos x) (W_pos x)
  density_integrable := density_integrable
  firstMoment := density_moment
  mass_small := v_mass_small

theorem measure_univ_ne_zero : potential.measure Set.univ ≠ 0 := by
  intro hz
  rw [PotentialData.measure,withDensity_apply_eq_zero potential.density_meas.ennreal_ofReal] at hz
  have he : {x : ℝ | ENNReal.ofReal (potential.density x) ≠ 0} = Set.univ := by
    ext x
    simp [ENNReal.ofReal_ne_zero_iff,show 0 < potential.density x from potential.density_pos x]
  rw [he,Set.univ_inter] at hz
  simp at hz

instance concreteNontrivial : Nontrivial (Ltwo potential.measure) := by
  let hf : MemLp (fun _ : ℝ => (1:ℂ)) 2 potential.measure := memLp_const 1
  refine ⟨⟨hf.toLp _,0,?_⟩⟩
  intro he
  have h1 := hf.coeFn_toLp
  rw [he] at h1
  have h2 := (Lp.coeFn_zero ℂ 2 potential.measure).symm.trans h1
  have h3 : ∀ᵐ _ : ℝ ∂potential.measure, False := by
    filter_upwards [h2] with x hx
    exact zero_ne_one (show (0:ℂ) = 1 from hx)
  apply measure_univ_ne_zero
  simpa [ae_iff] using h3

theorem v_exact (x : ℝ) : v x = deriv (deriv r) x/r x := by rw [r_second]; rfl
theorem kappa_exact (x : ℝ) : kappa x = (1-(deriv r x)^2)/r x^2 := by rw [r_prime]; rfl
theorem W_exact (x : ℝ) : W x = 4*v x-2*kappa x := rfl

theorem concrete_G_nuclear : M15.Fredholm.Nuclear potential.G := potential.G_astra_nuclear

theorem concrete_inverse :
    (1+potential.G*potential.V)*potential.Q = 1 ∧
      potential.Q*(1+potential.G*potential.V) = 1 :=
  ⟨potential.inv_left,potential.inv_right⟩

theorem concrete_relative_equation :
    (1+potential.G*potential.V)*potential.B = potential.G*potential.Wop :=
  potential.B_equation

theorem concrete_unique (T : Ltwo potential.measure →L[ℂ] Ltwo potential.measure)
    (hT : (1+potential.G*potential.V)*T = potential.G*potential.Wop) : T = potential.B :=
  potential.B_unique T hT

theorem concrete_pencil (σ z : ℂ) :
    (1+potential.G*potential.V)*(1-(σ*z) • potential.B) =
      1+potential.G*potential.V-(σ*z) • (potential.G*potential.Wop) :=
  potential.weighted_pencil σ z

theorem concrete_nuclear : M15.Fredholm.Nuclear potential.B := potential.B_astra_nuclear

theorem concrete_apex {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure))
    (a : ℂ) (ha : a ≠ 0) :
    M15.Fredholm.Statement b potential.B
      (fun z => a * M15.Fredholm.det b potential.B 1 z)
      (fun z => a * M15.Fredholm.det b potential.B (-1) z) :=
  potential.complex_apex b a ha

theorem concrete_absolute_apex {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo potential.measure))
    (Δ : (Ltwo potential.measure →L[ℂ] Ltwo potential.measure) → ℂ)
    (hp : M15.Fredholm.Jacobi b potential.G potential.V potential.Wop 1
      (Δ ∘ M15.Fredholm.line potential.G potential.V potential.Wop 1))
    (hm : M15.Fredholm.Jacobi b potential.G potential.V potential.Wop (-1)
      (Δ ∘ M15.Fredholm.line potential.G potential.V potential.Wop (-1))) :
    M15.Fredholm.Statement b potential.B
      (Δ ∘ M15.Fredholm.line potential.G potential.V potential.Wop 1)
      (Δ ∘ M15.Fredholm.line potential.G potential.V potential.Wop (-1)) :=
  potential.absolute_pencil_apex b Δ hp hm

end M15.Jost522.Fredholm.Eulerian
