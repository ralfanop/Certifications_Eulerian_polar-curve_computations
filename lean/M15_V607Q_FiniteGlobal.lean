import M15_V607Q_AbsoluteMomentum
import M15_V607I_FiniteSheetTransfer

/-! Exact-center transfer uniformly on every prescribed finite sheet family.
No expansion of the approximate momentum is needed in the stability proof. -/
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def absoluteMovingProfileMomentum (j : ℤ) (x : ℝ) (N L : ℕ) : ℂ :=
  (g.canonicalSheetFamily c j).absoluteProfileMomentum x N L

theorem finite_absolute_profile_momentum (S : Finset ℤ) (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      ‖g.movingSheetMomentum c j x-g.absoluteMovingProfileMomentum c j x N L‖≤
        C/g.generator.distance x^3*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  have H (j : ℤ) := (g.canonicalSheetFamily c j).absoluteProfileMomentum_accuracy N L
  choose C hC h using H
  let D := ∑ j∈S,C j
  have hD : 0≤D := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨D,hD,?_⟩
  have hu := finite_eventually_uniform S _ (fun j _ => h j)
  filter_upwards [hu,(real_distance_atTop g.hk n).eventually (eventually_ge_atTop (1:ℝ)),
    (log_distance_tendsto g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx hd hell
  intro j hj
  have hd0 : 0<g.generator.distance x := zero_lt_one.trans_le hd
  have he0 : 0<Real.log (g.generator.distance x) := zero_lt_one.trans_le hell
  have hCD : C j≤D := Finset.single_le_sum (fun i _ => hC i) hj
  exact (hx j hj).2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hCD (by positivity))
    (mixedFactor_nonneg hd0 he0 N L))

theorem finite_mixed_center_transfer (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) (b : ℤ → ℝ → ℂ) (H : ℝ) (hH : 0≤H)
    (hmom : ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      ‖g.movingSheetMomentum c j x-b j x‖≤
        H/g.generator.distance x^3*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let e := energy ζ
      let err := C/d*mixedFactor d (Real.log d) N L
      δ/d≤‖g.transferA c e d (b j x)‖ ∧ δ/d≤‖g.transferB c e d (b j x)‖ ∧
      g.transferA c e d (b j x)≠0 ∧ g.transferB c e d (b j x)≠0 ∧
      ‖g.impedance c ζ-g.transferImpedance c e d (b j x)‖≤err ∧
      ‖g.admittance c ζ-g.transferAdmittance c e d (b j x)‖≤err ∧
      ‖g.projectiveOp c R ζ-g.transferOp c R e d (b j x)‖≤err := by
  obtain ⟨K,δ,M,hK,hδ,hM,hTransfer⟩ := g.finite_sheet_momentum_global c S R hR
  let C := (1+M)*2*H/δ^2
  refine ⟨C,δ/2,by dsimp [C]; positivity,by positivity,?_⟩
  filter_upwards [hmom,hTransfer,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (max 1 (4*K*H/δ+1))),
    (log_distance_tendsto g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hm ht hd hell
  intro j hj
  dsimp only
  let d := g.generator.distance x
  let ell := Real.log d
  let a := mixedFactor d ell N L
  have hd1 : 1≤d := (le_max_left _ _).trans hd
  have hd0 : 0<d := zero_lt_one.trans_le hd1
  have he0 : 0<ell := zero_lt_one.trans_le hell
  have han : 0≤a := mixedFactor_nonneg hd0 he0 N L
  have hlarge : 4*K*H/δ+1≤d := (le_max_right _ _).trans hd
  have hmomentum : ‖g.movingSheetMomentum c j x-b j x‖≤H/d^3*a := hm j hj
  have hsmall := mixed_momentum_small hd1 hell hH hK hδ hlarge N L
  obtain ⟨hA0,hB0,hA,hB,hI,hD,hOp⟩ := ht j hj (b j x) (hmomentum.trans hsmall)
  have hI' : (2*d^2/δ^2)*‖g.movingSheetMomentum c j x-b j x‖≤C/d*a := by
    refine (mul_le_mul_of_nonneg_left hmomentum (by positivity)).trans ?_
    rw [mixed_transfer_multiplier hd0 hδ]
    apply mul_le_mul_of_nonneg_right _ han
    apply div_le_div_of_nonneg_right _ hd0.le
    dsimp [C]
    apply (div_le_div_iff_of_pos_right (by positivity : 0<δ^2)).2
    nlinarith [mul_nonneg hM.le hH]
  refine ⟨?_,?_,hA,hB,hI.trans hI',hD.trans hI',hOp.trans ?_⟩
  · exact (show (δ/2)/d=δ/(2*d) by ring).le.trans hA0
  · exact (show (δ/2)/d=δ/(2*d) by ring).le.trans hB0
  · refine (mul_le_mul_of_nonneg_left hmomentum (by positivity)).trans ?_
    rw [mul_assoc,mixed_transfer_multiplier hd0 hδ]
    rw [show M*((2*H/δ^2)/d*a)=(M*2*H/δ^2)/d*a by ring]
    apply mul_le_mul_of_nonneg_right _ han
    apply div_le_div_of_nonneg_right _ hd0.le
    dsimp [C]
    apply (div_le_div_iff_of_pos_right (by positivity : 0<δ^2)).2
    nlinarith

/-- Actual Jost ratios and weighted resolvent, with joint absolute mixed
error over any prescribed finite family of logarithmic sheets. -/
theorem absolute_profile_global_accuracy (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let e := energy ζ
      let b := g.absoluteMovingProfileMomentum c j x N L
      let err := C/d*mixedFactor d (Real.log d) N L
      δ/d≤‖g.transferA c e d b‖ ∧ δ/d≤‖g.transferB c e d b‖ ∧
      g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
      ‖g.impedance c ζ-g.transferImpedance c e d b‖≤err ∧
      ‖g.admittance c ζ-g.transferAdmittance c e d b‖≤err ∧
      ‖g.projectiveOp c R ζ-g.transferOp c R e d b‖≤err := by
  obtain ⟨H,hH,hmom⟩ := g.finite_absolute_profile_momentum c S N L
  exact g.finite_mixed_center_transfer c S R hR N L
    (fun j x => g.absoluteMovingProfileMomentum c j x N L) H hH hmom

end M15.Normalized.ComplexGeometry.LogGeometry
