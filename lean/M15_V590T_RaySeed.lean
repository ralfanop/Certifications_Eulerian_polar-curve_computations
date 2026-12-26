import M15_V590T_EndSystem

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.GeneralContour M15.Threshold

namespace RayData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

theorem modTail_norm_le_local {x : ℝ} (hx : d.R ≤ x) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ t ≥ x, ‖d.normalizedJost t‖ ≤ C) :
    ‖d.modTail x‖ ≤ C*d.tailMass x := by
  rw [d.modTail_integral]
  calc
    _ ≤ ∫ t in Ioi x, ‖Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [tailMass,← MeasureTheory.integral_const_mul]
      have hi : IntegrableOn (fun t => Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t) (Ioi x) := by
        have hh := (d.modSource_integrable.const_mul (d.inversePhase x)).integrableOn (s:=Ioi x)
        apply hh.congr
        filter_upwards [] with t
        unfold modSource inversePhase sourcePhase
        rw [← mul_assoc,← Complex.exp_add]
        congr 2
        ring
      apply integral_mono_ae hi.norm ((d.tailMass_integrable.mono_set (Ioi_subset_Ioi hx)).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hR := hx.trans_lt ht
      rw [norm_mul,d.source_value hR,d.weight_exact hR.le, norm_mul, mul_assoc]
      have hphase := exp_projected_bound q _ (d.coordinate_order x t ht.le)
      have hbound := mul_le_mul_of_nonneg_left (h t ht.le) (norm_nonneg (P k n c (shifted y t)*Jplus k n (shifted y t)))
      rw [← mul_assoc (2*I) q (d.coordinate t-d.coordinate x)]
      calc
        _ ≤ 1*(‖P k n c (shifted y t)*Jplus k n (shifted y t)‖*‖d.normalizedJost t‖) :=
          mul_le_mul_of_nonneg_right hphase (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          simpa only [mul_comm C] using hbound

end RayData

def modulation (r D f : ℂ) : ℂ := Complex.exp (r*D)*f

def modMomentum (r D f p : ℂ) : ℂ := Complex.exp (r*D)*(p+r*f)/r

theorem exp_phase_cancel (r D : ℂ) :
    Complex.exp (r*D)*Complex.exp (-r*D)=1 := by
  rw [← Complex.exp_add,show r*D+-r*D=0 by ring,Complex.exp_zero]

theorem ray_modulation {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (r : ℂ)
    (d : RayData k n c y q) (hI : I*q = -r) (x : ℝ) :
    modulation r (d.coordinate x) (d.jost x)=d.normalizedJost x := by
  unfold modulation RayData.jost
  rw [hI,← mul_assoc,exp_phase_cancel,one_mul]

theorem ray_modMomentum {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (r : ℂ)
    (d : RayData k n c y q) (hI : I*q = -r) (x : ℝ) :
    modMomentum r (d.coordinate x) (d.jost x) (d.spatialMomentum x)= -d.modTail x/r := by
  unfold modMomentum RayData.jost RayData.spatialMomentum
  rw [hI]
  congr 1
  rw [show Complex.exp (r*d.coordinate x)*
      (Complex.exp (-r*d.coordinate x)*(-r*d.normalizedJost x-d.modTail x)+
        r*(Complex.exp (-r*d.coordinate x)*d.normalizedJost x)) =
      (Complex.exp (r*d.coordinate x)*Complex.exp (-r*d.coordinate x))*(-d.modTail x) by ring,
    exp_phase_cancel,one_mul]

theorem moving_ray_seed_bound {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R, ∀ y : ℝ, |y| ≤ T →
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)),
      d.R ≤ x →
      ‖(modulation (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x)-1,
        modMomentum (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x) (d.spatialMomentum x))‖
      ≤ C/(scaledGenerator k hk.le n).distance x^2 := by
  let g := scaledGenerator k hk.le n
  obtain ⟨R,C,hR,hC,hm⟩ := tail_mass_actual hk hn c hT
  obtain ⟨S,E,hS,hE,hs⟩ := actual_ray_matching_small hk hn c hT
  refine ⟨max R S,max C E,hR.trans_le (le_max_left _ _),hC.trans_le (le_max_left _ _),fun x hx y hy d hd => ?_⟩
  have hxR := (le_max_left R S).trans hx
  have hxS := (le_max_right R S).trans hx
  have hdx : 0 < g.distance x := (hR.trans_le hxR).trans_le
    (g.distance_ge (hR.trans_le hxR).le)
  have hsmall' := hs x hxS y hy d hd
  have hI : I*(I/(g.distance x:ℂ)) = -(1/(g.distance x:ℂ)) := by
    rw [← mul_div_assoc,I_mul_I,neg_div]
  have hmass : d.tailMass x ≤ C/(3*g.distance x^3) := by
    unfold RayData.tailMass
    have he : (∫ t in Ioi x, ‖d.weight t‖) =
        ∫ t in Ioi x, ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [d.weight_exact (hd.trans (le_of_lt hu))]
    rw [he]
    exact (hm x hxR y hy).2
  rw [ray_modulation _ d hI,ray_modMomentum _ d hI]
  change max ‖d.normalizedJost x-1‖ ‖-d.modTail x/(1/(g.distance x:ℂ))‖ ≤ _
  apply max_le
  · exact (hsmall' x le_rfl).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [norm_div,norm_neg,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hdx.le]
    have hb := d.modTail_norm_le_local hd 2 (by norm_num) (fun t ht => (hsmall' t ht).1)
    have hh := hb.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2*(C/(3*g.distance x^3)) := hh
      _ ≤ (max C E/g.distance x^2)*(1/g.distance x) := by
        rw [show 2*(C/(3*g.distance x^3))=(2*C/3)/g.distance x^3 by ring,
          show max C E/g.distance x^2*(1/g.distance x)=max C E/g.distance x^3 by ring]
        exact div_le_div_of_nonneg_right (by linarith [le_max_left C E]) (by positivity)

end M15.Normalized.ComplexGeometry
