import M15_V590S_RaySmall
import M15_V590S_FreeCross

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.Threshold M15.GeneralContour
open M15.Jost522.Fredholm (rightTail)
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

theorem freeCross_ray_exact (x : ℝ) :
    freeCross (-I*q) (d.coordinate x) (d.jost x) (d.spatialMomentum x) =
      -(∫ t in Ioi x, d.modSource t) := by
  unfold freeCross jost spatialMomentum modTail rightTail
  have h : Complex.exp (I*q*d.coordinate x)*Complex.exp (I*q*d.coordinate x)*
      d.inversePhase x=1 := by
    unfold inversePhase
    rw [← Complex.exp_add,← Complex.exp_add,show I*q*d.coordinate x+I*q*d.coordinate x+
      -(2*I*q*d.coordinate x)=0 by ring,Complex.exp_zero]
  rw [show -(-I*q)*d.coordinate x=I*q*d.coordinate x by ring]
  linear_combination -h * (∫ t in Ioi x, d.modSource t)

def bornTail (x : ℝ) : ℂ := ∫ t in Ioi x, d.sourcePhase t*d.weight t

theorem bornTail_integrable {x : ℝ} (hx : d.R ≤ x) :
    IntegrableOn (fun t => d.sourcePhase t*d.weight t) (Ioi x) := by
  have hi : IntegrableOn d.weight (Ioi x) := by
    apply (d.tailMass_integrable.mono_set (Ioi_subset_Ioi hx)).mono'
      d.weight_cont.aestronglyMeasurable
    filter_upwards [] with t
    exact le_rfl
  exact hi.bdd_mul d.sourcePhase_cont.aestronglyMeasurable ⟨_,d.sourcePhase_bound⟩

theorem ray_born_error {x : ℝ} (hx : d.R ≤ x) (E : ℝ) (_hE : 0 ≤ E)
    (he : ∀ t ≥ x, ‖d.normalizedJost t-1‖ ≤ E) :
    ‖freeCross (-I*q) (d.coordinate x) (d.jost x) (d.spatialMomentum x)+d.bornTail x‖ ≤
      ‖d.sourcePhase x‖*E*d.tailMass x := by
  rw [d.freeCross_ray_exact, bornTail]
  have hi := d.bornTail_integrable hx
  rw [add_comm,← sub_eq_add_neg,← integral_sub hi d.modSource_integrable.integrableOn]
  have hmajor := (d.tailMass_integrable.mono_set (Ioi_subset_Ioi hx)).const_mul (‖d.sourcePhase x‖*E)
  calc
    _ ≤ ∫ t in Ioi x, ‖d.sourcePhase t*d.weight t-d.modSource t‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [tailMass,← MeasureTheory.integral_const_mul]
      apply integral_mono_ae (hi.sub d.modSource_integrable.integrableOn).norm hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htR := hx.trans (le_of_lt ht)
      have hphase : ‖d.sourcePhase t‖ ≤ ‖d.sourcePhase x‖ := by
        have heq : d.sourcePhase t = d.sourcePhase x*Complex.exp (2*I*q*(d.coordinate t-d.coordinate x)) := by
          unfold sourcePhase; rw [← Complex.exp_add]; congr 1; ring
        rw [heq,norm_mul]
        exact (mul_le_mul_of_nonneg_left (exp_projected_bound q _ (d.coordinate_order x t ht.le)) (norm_nonneg _)).trans_eq (mul_one _)
      change ‖d.sourcePhase t*d.weight t-d.modSource t‖ ≤ (‖d.sourcePhase x‖*E)*‖d.weight t‖
      rw [modSource,source,indicator_of_mem (show t ∈ Ioi d.R from hx.trans_lt ht),
        show d.sourcePhase t*d.weight t-d.sourcePhase t*(d.weight t*d.normalizedJost t)=
          -(d.sourcePhase t*(d.normalizedJost t-1)*d.weight t) by ring,norm_neg,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hphase (he t ht.le) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

end M15.Normalized.ComplexGeometry.RayData

namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

/-- At the moving matching point on a deck ray the full nonlinear
horizontal-ray contribution differs from its Born integral by O(d^-5).
This error is strictly smaller than the cubic deck scale. -/
theorem actual_ray_born_error {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
      ‖freeCross (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x)
        (d.spatialMomentum x)+d.bornTail x‖ ≤ C/(scaledGenerator k hk.le n).distance x^5 := by
  let g := scaledGenerator k hk.le n
  obtain ⟨R,C,hR,hC,hm⟩ := tail_mass_actual hk hn c (abs_nonneg y)
  obtain ⟨T,E,hT,hE,hs⟩ := actual_ray_matching_small hk hn c (abs_nonneg y)
  have H := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at H
  have hh := Complex.continuous_re.continuousAt.tendsto.comp H
  have hpos := tendsto_const_nhds.eventually_lt hh (by norm_num : (0:ℝ)<(1:ℂ).re)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hpos
  refine ⟨max (max R T) S,E*C,hR.trans_le ((le_max_left R T).trans (le_max_left _ _)),
    by positivity,fun x hx d hd => ?_⟩
  have hxR := (le_max_left R T).trans ((le_max_left _ _).trans hx)
  have hxT := (le_max_right R T).trans ((le_max_left _ _).trans hx)
  have hxS := (le_max_right (max R T) S).trans hx
  have hx0 := hR.trans_le hxR
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have hmass : d.tailMass x ≤ C/(3*g.distance x^3) := by
    unfold tailMass
    have he : (∫ t in Ioi x, ‖d.weight t‖) =
        ∫ t in Ioi x, ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ‖d.weight t‖=_
      rw [d.weight_exact (hd.trans ht.le)]
    rw [he]
    exact (hm x hxR y le_rfl).2
  have hh' := d.ray_born_error hd (E/g.distance x^2) (by positivity)
    (fun t ht => (hs x hxT y le_rfl d hd t ht).2)
  have hq : -I*(I/(g.distance x:ℂ)) = 1/(g.distance x:ℂ) := by
    rw [← mul_div_assoc,neg_mul,Complex.I_mul_I,neg_neg]
  rw [hq] at hh'
  have hphase : ‖d.sourcePhase x‖ ≤ 1 := by
    rw [sourcePhase,Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp]
    rw [d.coordinate_exact hd]
    change (2*I*(I/(g.distance x:ℂ))*continuedDistance k hk.le n x y).re ≤ 0
    have he : 2*I*(I/(g.distance x:ℂ))*continuedDistance k hk.le n x y =
        -2*(continuedDistance k hk.le n x y/(g.distance x:ℂ)) := by
      rw [← mul_div_assoc,mul_assoc (2:ℂ) I I,Complex.I_mul_I]
      ring
    rw [he,Complex.mul_re]
    have hr := hS x hxS
    change 0 < (continuedDistance k hk.le n x y/(g.distance x:ℂ)).re at hr
    rw [Complex.div_ofReal_re] at hr
    norm_num
    linarith
  apply hh'.trans
  calc
    _ ≤ 1*(E/g.distance x^2)*(C/(3*g.distance x^3)) := mul_le_mul
      (mul_le_mul_of_nonneg_right hphase (by positivity)) hmass (d.tailMass_nonneg x) (by positivity)
    _ = (E*C/3)/g.distance x^5 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end M15.Normalized.ComplexGeometry
