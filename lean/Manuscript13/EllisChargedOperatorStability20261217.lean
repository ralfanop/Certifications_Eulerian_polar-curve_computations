import Manuscript13.EllisGaugeKernel20261216
import Manuscript13.EllisGaugeStability20261217
import Manuscript13.EllisOperatorSensitivity20261217
import Manuscript13.EllisResolventParameters20261216
/-! Quantitative stability of the actual charged Ellis operator. -/
open MeasureTheory
namespace Manuscript13.EllisChargedOperatorStability20261217
noncomputable section
open Manuscript13.EllisComplexResolvent20261127
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.EllisGaugeKernel20261216
open Manuscript13.EllisGaugeStability20261217
open Manuscript13.EllisOperatorSensitivity20261217
open Manuscript13.EllisResolventParameters20261216
def chargedEllis (a q k : ℝ) (ha : 0<a) (hk : 0<k) : H →L[ℂ] H :=
  gaugedBirman (fun x=>Real.arctan (x/a)) (by fun_prop) q a k ha hk
theorem angularGauge_isometry (a : ℝ) (ha : 0<a) (q : ℝ) (f : H) :
    ‖angularGauge a ha q f‖=‖f‖ := gauge_isometry _ _ q f
theorem angularGauge_contraction (a : ℝ) (ha : 0<a) (q : ℝ) :
    ‖angularGauge a ha q‖≤1 := gauge_contraction _ _ q
theorem angularGauge_inverse (a : ℝ) (ha : 0<a) (q : ℝ) (f : H) :
    angularGauge a ha (-q) (angularGauge a ha q f)=f := gauge_inverse _ _ q f
theorem angularGauge_add (a : ℝ) (ha : 0<a) (p q : ℝ) (f : H) :
    angularGauge a ha (p+q) f=angularGauge a ha p (angularGauge a ha q f) := gauge_add _ _ p q f
theorem chargedEllis_apply (a q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) :
    chargedEllis a q k ha hk f=angularGauge a ha q (birmanSchwinger a k ha hk (angularGauge a ha (-q) f)) := rfl
theorem chargedEllis_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    chargedEllis a 0 k ha hk=birmanSchwinger a k ha hk := by
  apply ContinuousLinearMap.ext
  intro f
  rw [chargedEllis_apply,neg_zero,angularGauge_zero,angularGauge_zero]
theorem chargedEllis_intertwines (a q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) :
    chargedEllis a q k ha hk (angularGauge a ha q f)=angularGauge a ha q (birmanSchwinger a k ha hk f) := by
  rw [chargedEllis_apply,angularGauge_inverse]
theorem chargedEllis_norm (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a q k ha hk‖=‖birmanSchwinger a k ha hk‖ :=
  gaugedBirman_norm_eq _ _ q a k ha hk
theorem chargedEllis_upper (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a q k ha hk‖≤1/(a^2*k^2) := by
  rw [chargedEllis_norm]
  exact bs_operator_norm a k ha hk
theorem angularGauge_difference_apply (a : ℝ) (ha : 0<a) (p q : ℝ) (f : H) :
    ‖angularGauge a ha p f-angularGauge a ha q f‖≤(Real.pi*|p-q|)*‖f‖ :=
  (ContinuousLinearMap.le_opNorm (angularGauge a ha p-angularGauge a ha q) f).trans
    (mul_le_mul_of_nonneg_right (angularGauge_bound a ha p q) (norm_nonneg _))
theorem chargedEllis_charge_difference_apply (a p q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) :
    chargedEllis a p k ha hk f-chargedEllis a q k ha hk f=
      (angularGauge a ha p-angularGauge a ha q) (birmanSchwinger a k ha hk (angularGauge a ha (-p) f))+
      angularGauge a ha q (birmanSchwinger a k ha hk ((angularGauge a ha (-p)-angularGauge a ha (-q)) f)) := by
  rw [chargedEllis_apply,chargedEllis_apply]
  simp only [ContinuousLinearMap.sub_apply,map_sub]
  abel
theorem chargedEllis_charge_difference (a p q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a p k ha hk-chargedEllis a q k ha hk‖≤2*Real.pi*|p-q| *‖birmanSchwinger a k ha hk‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖chargedEllis a p k ha hk f-chargedEllis a q k ha hk f‖≤_
  rw [chargedEllis_charge_difference_apply a p q k ha hk f]
  let T := birmanSchwinger a k ha hk
  let C := Real.pi*|p-q|
  have h1 : ‖(angularGauge a ha p-angularGauge a ha q) (T (angularGauge a ha (-p) f))‖≤C*(‖T‖*‖f‖) := by
    apply (angularGauge_difference_apply a ha p q _).trans
    apply mul_le_mul_of_nonneg_left _ (by change 0 ≤ Real.pi * |p-q|; positivity)
    rw [← angularGauge_isometry a ha (-p) f]
    exact ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖angularGauge a ha q (T ((angularGauge a ha (-p)-angularGauge a ha (-q)) f))‖≤‖T‖*(C*‖f‖) := by
    rw [angularGauge_isometry]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
    have h := angularGauge_difference_apply a ha (-p) (-q) f
    rw [show -p-(-q)=-(p-q) by ring,abs_neg] at h
    exact h
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by dsimp [T,C]; ring
theorem chargedEllis_charge_explicit (a p q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a p k ha hk-chargedEllis a q k ha hk‖≤2*Real.pi*|p-q|/(a^2*k^2) := by
  apply (chargedEllis_charge_difference a p q k ha hk).trans
  calc
    _ ≤ 2*Real.pi*|p-q| *(1/(a^2*k^2)) :=
      mul_le_mul_of_nonneg_left (bs_operator_norm a k ha hk) (by positivity)
    _ = _ := by ring
theorem chargedEllis_shift_difference_apply (a q k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) (f : H) :
    chargedEllis a q k ha hk f-chargedEllis a q l ha hl f=
      angularGauge a ha q ((birmanSchwinger a k ha hk-birmanSchwinger a l ha hl) (angularGauge a ha (-q) f)) := by
  rw [chargedEllis_apply,chargedEllis_apply,ContinuousLinearMap.sub_apply,map_sub]
theorem chargedEllis_shift_difference (a q k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) :
    ‖chargedEllis a q k ha hk-chargedEllis a q l ha hl‖=
      ‖birmanSchwinger a k ha hk-birmanSchwinger a l ha hl‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖chargedEllis a q k ha hk f-chargedEllis a q l ha hl f‖≤_
    rw [chargedEllis_shift_difference_apply,angularGauge_isometry]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [angularGauge_isometry])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have h := ContinuousLinearMap.le_opNorm (chargedEllis a q k ha hk-chargedEllis a q l ha hl) (angularGauge a ha q f)
    change ‖chargedEllis a q k ha hk (angularGauge a ha q f)-chargedEllis a q l ha hl (angularGauge a ha q f)‖≤_ at h
    rw [chargedEllis_intertwines,chargedEllis_intertwines,← map_sub,angularGauge_isometry,angularGauge_isometry] at h
    exact h
theorem chargedEllis_shift_explicit (a q k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) :
    ‖chargedEllis a q k ha hk-chargedEllis a q l ha hl‖≤|l^2-k^2|/(a^2*k^2*l^2) := by
  rw [chargedEllis_shift_difference]
  apply (bs_shift_difference_bound a k l ha hk hl).trans
  calc
    _ ≤ (1/a^2)*(|l^2-k^2|/(k^2*l^2)) :=
      mul_le_mul_of_nonneg_left (resolvent_difference_norm k l hk hl) (by positivity)
    _ = _ := by ring
theorem chargedEllis_joint_bound (a p q k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) :
    ‖chargedEllis a p k ha hk-chargedEllis a q l ha hl‖≤
      2*Real.pi*|p-q|/(a^2*k^2)+|l^2-k^2|/(a^2*k^2*l^2) := by
  have he : chargedEllis a p k ha hk-chargedEllis a q l ha hl=
      (chargedEllis a p k ha hk-chargedEllis a q k ha hk)+(chargedEllis a q k ha hk-chargedEllis a q l ha hl) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (chargedEllis_charge_explicit a p q k ha hk) (chargedEllis_shift_explicit a q k l ha hk hl))
theorem chargedEllis_eigen_transport (a q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) (lam : ℂ)
    (h : birmanSchwinger a k ha hk f=lam • f) :
    chargedEllis a q k ha hk (angularGauge a ha q f)=lam • angularGauge a ha q f := by
  rw [chargedEllis_intertwines,h,map_smul]
theorem chargedEllis_residual (a q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) (lam : ℂ) :
    ‖chargedEllis a q k ha hk (angularGauge a ha q f)-lam • angularGauge a ha q f‖=
      ‖birmanSchwinger a k ha hk f-lam • f‖ := by
  rw [chargedEllis_intertwines,← map_smul,← map_sub,angularGauge_isometry]
theorem chargedEllis_charge_transport (a p q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) :
    chargedEllis a (p+q) k ha hk (angularGauge a ha p f)=angularGauge a ha p (chargedEllis a q k ha hk f) := by
  rw [chargedEllis_apply,← angularGauge_add,show -(p+q)+p= -q by ring,angularGauge_add,chargedEllis_apply]
theorem chargedEllis_uncharged_bound (a q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a q k ha hk-birmanSchwinger a k ha hk‖≤2*Real.pi*|q|/(a^2*k^2) := by
  have h := chargedEllis_charge_explicit a q 0 k ha hk
  rwa [chargedEllis_zero,sub_zero] at h
theorem chargedEllis_joint_vector_bound (a p q k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) (f : H) :
    ‖chargedEllis a p k ha hk f-chargedEllis a q l ha hl f‖≤
      (2*Real.pi*|p-q|/(a^2*k^2)+|l^2-k^2|/(a^2*k^2*l^2))*‖f‖ :=
  (ContinuousLinearMap.le_opNorm (chargedEllis a p k ha hk-chargedEllis a q l ha hl) f).trans
    (mul_le_mul_of_nonneg_right (chargedEllis_joint_bound a p q k l ha hk hl) (norm_nonneg _))
theorem chargedEllis_gauge_norm_independence (a p q k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖chargedEllis a p k ha hk‖=‖chargedEllis a q k ha hk‖ := by
  rw [chargedEllis_norm,chargedEllis_norm]
theorem chargedEllis_vector_upper (a q k : ℝ) (ha : 0<a) (hk : 0<k) (f : H) :
    ‖chargedEllis a q k ha hk f‖≤(1/(a^2*k^2))*‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (chargedEllis_upper a q k ha hk) (norm_nonneg _))
end
end Manuscript13.EllisChargedOperatorStability20261217
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis
#print axioms Manuscript13.EllisChargedOperatorStability20261217.angularGauge_isometry
#print axioms Manuscript13.EllisChargedOperatorStability20261217.angularGauge_contraction
#print axioms Manuscript13.EllisChargedOperatorStability20261217.angularGauge_inverse
#print axioms Manuscript13.EllisChargedOperatorStability20261217.angularGauge_add
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_apply
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_zero
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_intertwines
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_norm
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_upper
#print axioms Manuscript13.EllisChargedOperatorStability20261217.angularGauge_difference_apply
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_charge_difference_apply
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_charge_difference
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_charge_explicit
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_shift_difference_apply
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_shift_difference
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_shift_explicit
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_joint_bound
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_eigen_transport
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_residual
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_charge_transport
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_uncharged_bound
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_joint_vector_bound
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_gauge_norm_independence
#print axioms Manuscript13.EllisChargedOperatorStability20261217.chargedEllis_vector_upper
