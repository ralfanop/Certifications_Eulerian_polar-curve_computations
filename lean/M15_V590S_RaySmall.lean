import M15_V590S_RayMass

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

def tailMass (x : ℝ) : ℝ := ∫ t in Ioi x, ‖d.weight t‖

theorem tailMass_integrable : IntegrableOn (fun t => ‖d.weight t‖) (Ioi d.R) := by
  apply (d.density_integrable.const_mul d.C).mono'
    d.weight_cont.norm.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (d.weight_bound t).trans_eq (by unfold density; ring)

theorem tailMass_nonneg (x : ℝ) : 0 ≤ d.tailMass x :=
  integral_nonneg fun _ => norm_nonneg _

theorem tailMass_antitone {x t : ℝ} (hx : d.R ≤ x) (hxt : x ≤ t) :
    d.tailMass t ≤ d.tailMass x := by
  apply setIntegral_mono_set (d.tailMass_integrable.mono_set (Ioi_subset_Ioi hx))
    (Eventually.of_forall fun _ => norm_nonneg _)
  exact ae_of_all _
    (fun _ h => hxt.trans_lt h)

theorem deviation_bound {x t : ℝ} (hx : d.R ≤ x) (hxt : x ≤ t)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u ≥ x, ‖d.normalizedJost u‖ ≤ B) :
    ‖d.normalizedJost t-1‖ ≤ B*(d.tailMass x/‖q‖) := by
  have ht := hx.trans hxt
  have h := d.normalizedJost_physical_integral ht
  rw [h,add_sub_cancel_left]
  let f := fun u => (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))*
      (P k n c (shifted y u)*Jplus k n (shifted y u))*d.normalizedJost u
  change ‖∫ u in Ioi t, f u‖ ≤ _
  have hmajor := (d.tailMass_integrable.mono_set (Ioi_subset_Ioi ht)).const_mul (B/‖q‖)
  have hb' : ∀ᵐ u ∂volume.restrict (Ioi t), ‖f u‖ ≤ B/‖q‖ * ‖d.weight u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huR := ht.trans (le_of_lt hu)
    have hexp := exp_projected_bound q _ (d.coordinate_order _ _ hu.le)
    have hg : ‖(I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))‖ ≤ ‖q‖⁻¹ := by
      have hh := norm_sub_le (1:ℂ) (Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))
      rw [norm_one] at hh
      rw [norm_mul,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
      have hq := norm_pos_iff.mpr d.nonzero
      rw [← mul_one ‖q‖⁻¹,le_inv_mul_iff₀ hq]
      have he : ‖q‖ * (1/(2*‖q‖)) = 1/2 := by field_simp [hq.ne'] <;> ring
      rw [← mul_assoc,he]
      linarith
    unfold f
    rw [← d.weight_exact huR,norm_mul,norm_mul]
    calc
      _ ≤ ‖q‖⁻¹*‖d.weight u‖*B := mul_le_mul
        (mul_le_mul_of_nonneg_right hg (norm_nonneg _)) (hb u (hxt.trans hu.le))
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hf : AEStronglyMeasurable f (volume.restrict (Ioi t)) := by
    apply AEStronglyMeasurable.mul _ d.normalizedJost_meas.aestronglyMeasurable
    have hh : ContinuousOn (fun u => (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))*
      (P k n c (shifted y u)*Jplus k n (shifted y u))) (Ioi t) := by
      apply ContinuousOn.congr (f:=fun u => (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))*d.weight u)
      · exact ((continuous_const.mul (continuous_const.sub ((continuous_const.mul
          (d.coordinate_cont.sub continuous_const)).cexp))).mul d.weight_cont).continuousOn
      · intro u hu
        dsimp only
        rw [d.weight_exact (ht.trans (le_of_lt hu))]
    exact hh.aestronglyMeasurable measurableSet_Ioi
  have hi := hmajor.mono' hf hb'
  calc
    _ ≤ ∫ u in Ioi t, ‖f u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi t, B/‖q‖ * ‖d.weight u‖ := integral_mono_ae hi.norm hmajor hb'
    _ = B/‖q‖ * d.tailMass t := by rw [MeasureTheory.integral_const_mul,tailMass]
    _ ≤ B/‖q‖ * d.tailMass x := mul_le_mul_of_nonneg_left (d.tailMass_antitone hx hxt) (by positivity)
    _ = _ := by ring

/-- The full Volterra solution, not only its first iteration, is close
to the outgoing free wave when the actual tail mass is small. -/
theorem normalizedJost_small_tail {x : ℝ} (hx : d.R ≤ x)
    (hsmall : d.tailMass x/‖q‖ ≤ 1/2) :
    ∀ t ≥ x, ‖d.normalizedJost t‖ ≤ 2 ∧
      ‖d.normalizedJost t-1‖ ≤ 2*d.tailMass x/‖q‖ := by
  let S := {a : ℝ | ∃ t ≥ x, a = ‖d.normalizedJost t‖}
  have hS : S.Nonempty := ⟨_,x,le_rfl,rfl⟩
  have hSup : BddAbove S := ⟨_,fun a ha => by
    obtain ⟨t,_,rfl⟩ := ha
    exact d.normalizedJost_bounded t⟩
  let B := sSup S
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_csSup hSup ⟨x,le_rfl,rfl⟩)
  have hb (t : ℝ) (ht : x ≤ t) : ‖d.normalizedJost t‖ ≤ B :=
    le_csSup hSup ⟨t,ht,rfl⟩
  have he (t : ℝ) (ht : x ≤ t) : ‖d.normalizedJost t‖ ≤ 1+B*(d.tailMass x/‖q‖) := by
    have hh := norm_sub_le (d.normalizedJost t) (1:ℂ)
    calc
      _ = ‖(d.normalizedJost t-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖d.normalizedJost t-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [d.deviation_bound hx ht hB hb]
  have hmain : B ≤ 1+B*(d.tailMass x/‖q‖) :=
    csSup_le hS (fun a ha => by obtain ⟨t,ht,rfl⟩ := ha; exact he t ht)
  have hB2 : B ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsmall hB]
  intro t ht
  refine ⟨(hb t ht).trans hB2,?_⟩
  have hh := d.deviation_bound hx ht hB hb
  exact hh.trans ((mul_le_mul_of_nonneg_right hB2
    (div_nonneg (d.tailMass_nonneg x) (norm_nonneg q))).trans_eq (by ring))

end M15.Normalized.ComplexGeometry.RayData

namespace M15.Normalized.ComplexGeometry
open RayData

/-- Uniform quadratic smallness of the full Volterra tail at the
moving matching point q=i/distance(x), for all fixed deformation bands.
The bound is independent of the choice of ray data as long as that
data is valid at the matching point. -/
theorem actual_ray_matching_small {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ B →
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
      ∀ t ≥ x, ‖d.normalizedJost t‖ ≤ 2 ∧
        ‖d.normalizedJost t-1‖ ≤ C/(scaledGenerator k hk.le n).distance x^2 := by
  obtain ⟨R,C,hR,hC,h⟩ := tail_mass_actual hk hn c hB
  let g := scaledGenerator k hk.le n
  let T := max R (max 1 (2*C+1))
  refine ⟨T,2*C,hR.trans_le (le_max_left _ _),by positivity,fun x hx y hy d hd t ht => ?_⟩
  have hxR := (le_max_left R _).trans hx
  have hxC := (le_max_right 1 (2*C+1)).trans ((le_max_right R _).trans hx)
  have hx0 : 0 < x := hR.trans_le hxR
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have hnorm : ‖I/(g.distance x:ℂ)‖ = 1/g.distance x := by
    rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hmass : d.tailMass x ≤ C/(3*g.distance x^3) := by
    unfold RayData.tailMass
    have he : (∫ t in Ioi x, ‖d.weight t‖) =
        ∫ t in Ioi x, ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [d.weight_exact (hd.trans (le_of_lt hu))]
    rw [he]
    exact (h x hxR y hy).2
  have hf : d.tailMass x/‖I/(g.distance x:ℂ)‖ ≤ C/(3*g.distance x^2) := by
    rw [hnorm]
    apply (div_le_iff₀ (by positivity)).mpr
    have he : C/(3*g.distance x^2)*(1/g.distance x)= C/(3*g.distance x^3) := by
      field_simp [hp.ne'] <;> ring <;> simp
    rwa [he]
  have hsmall : d.tailMass x/‖I/(g.distance x:ℂ)‖ ≤ 1/2 := by
    apply hf.trans
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := g.distance_ge hx0.le
    nlinarith [sq_nonneg (g.distance x-1)]
  have hh := d.normalizedJost_small_tail hd hsmall t ht
  refine ⟨hh.1,hh.2.trans ?_⟩
  calc
    _ = 2*(d.tailMass x/‖I/(g.distance x:ℂ)‖) := by ring
    _ ≤ 2*(C/(3*g.distance x^2)) := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ _ := by
      change 2*(C/(3*g.distance x^2)) ≤ 2*C/g.distance x^2
      rw [show 2*(C/(3*g.distance x^2))=(2*C/3)/g.distance x^2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end M15.Normalized.ComplexGeometry
