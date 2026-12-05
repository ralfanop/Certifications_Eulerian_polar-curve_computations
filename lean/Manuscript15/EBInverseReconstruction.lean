import Mathlib

noncomputable section

namespace Manuscript15.EBInverseReconstruction

def invariant (a m l : ℝ) : ℝ := a^2 + m^2/(l+1)^2
def gamma (l : ℝ) : ℝ := (2*l+1)^2*(2*l+3)^2/(l*(l+2))
def scaleSq (l i j : ℝ) : ℝ := ((l+2)^2*j-(l+1)^2*i)/(2*l+3)
def massSq (l i j : ℝ) : ℝ := (l+1)^2*(l+2)^2/(2*l+3)*(i-j)

/-- The exact ratio supplied by the normalized Maxwell threshold hierarchy. -/
theorem invariant_from_threshold_ratio (a m l t tnext : ℝ)
    (ha : 0<a) (hl : 1≤l) (ht : 0<t)
    (h : tnext = t*a^2/gamma l*(1+(m/a)^2/(l+1)^2)) :
    gamma l*(tnext/t)=invariant a m l := by
  have hg : gamma l ≠ 0 := by unfold gamma; positivity
  have h1 : l+1 ≠ 0 := by linarith
  rw [h]
  unfold invariant
  field_simp [ne_of_gt ha,ne_of_gt ht,hg,h1]
  <;> ring

theorem reconstruct_scaleSq (a m l : ℝ) (hl : 1≤l) :
    scaleSq l (invariant a m l) (invariant a m (l+1))=a^2 := by
  have h1 : l+1 ≠ 0 := by linarith
  have h2 : l+2 ≠ 0 := by linarith
  have h3 : 2*l+3 ≠ 0 := by linarith
  unfold scaleSq invariant
  rw [show l+1+1=l+2 by ring]
  field_simp [h1,h2,h3]
  <;> ring

theorem reconstruct_massSq (a m l : ℝ) (hl : 1≤l) :
    massSq l (invariant a m l) (invariant a m (l+1))=m^2 := by
  have h1 : l+1 ≠ 0 := by linarith
  have h2 : l+2 ≠ 0 := by linarith
  have h3 : 2*l+3 ≠ 0 := by linarith
  unfold massSq invariant
  rw [show l+1+1=l+2 by ring]
  field_simp [h1,h2,h3]
  <;> ring

theorem reconstruct_scale (a m l : ℝ) (ha : 0≤a) (hl : 1≤l) :
    Real.sqrt (scaleSq l (invariant a m l) (invariant a m (l+1)))=a := by
  rw [reconstruct_scaleSq a m l hl,Real.sqrt_sq ha]

theorem reconstruct_mass (a m l : ℝ) (hm : 0≤ m) (hl : 1≤l) :
    Real.sqrt (massSq l (invariant a m l) (invariant a m (l+1)))=m := by
  rw [reconstruct_massSq a m l hl,Real.sqrt_sq hm]

theorem inverse_unique (a m a' m' l : ℝ)
    (ha : 0≤a) (hm : 0≤ m) (ha' : 0≤a') (hm' : 0≤ m') (hl : 1≤l)
    (h1 : invariant a m l=invariant a' m' l)
    (h2 : invariant a m (l+1)=invariant a' m' (l+1)) :
    a=a' ∧ m=m' := by
  constructor
  · rw [← reconstruct_scale a m l ha hl, h1,h2,reconstruct_scale a' m' l ha' hl]
  · rw [← reconstruct_mass a m l hm hl,h1,h2,reconstruct_mass a' m' l hm' hl]

theorem gamma_first : gamma 1=75 ∧ gamma 2=1225/8 := by norm_num [gamma]

theorem first_three (a m : ℝ) (ha : 0≤a) (hm : 0≤ m) :
    a=Real.sqrt ((9*invariant a m 2-4*invariant a m 1)/5) ∧
    m=6/Real.sqrt 5*Real.sqrt (invariant a m 1-invariant a m 2) := by
  have h1 := reconstruct_scale a m 1 ha (by norm_num)
  have h2 := reconstruct_mass a m 1 hm (by norm_num)
  norm_num [scaleSq,massSq] at h1 h2
  constructor
  · exact h1.symm
  · have hd : 0≤invariant a m 1-invariant a m 2 := by
      unfold invariant
      norm_num
      nlinarith [sq_nonneg m]
    have h2' : Real.sqrt ((36/5:ℝ)*(invariant a m 1-invariant a m 2))=m := by
      simpa [massSq] using reconstruct_mass a m 1 hm (by norm_num)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤36/5),Real.sqrt_div (by norm_num : (0:ℝ)≤36)] at h2'
    norm_num at h2'
    exact h2'.symm

theorem scale_error (l i j di dj ei ej : ℝ) (hl : 1≤l)
    (hi : |di| ≤ ei) (hj : |dj| ≤ ej) :
    |scaleSq l (i+di) (j+dj)-scaleSq l i j| ≤
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by
  have hp : 0<2*l+3 := by linarith
  have he : scaleSq l (i+di) (j+dj)-scaleSq l i j =
      ((l+2)^2*dj-(l+1)^2*di)/(2*l+3) := by unfold scaleSq; ring
  rw [he,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have ht := abs_add_le ((l+2)^2*dj) (-((l+1)^2*di))
  rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (l+2)),
    abs_of_nonneg (sq_nonneg (l+1))] at ht
  exact ht.trans (by
    have h1 := mul_le_mul_of_nonneg_left hi (sq_nonneg (l+1))
    have h2 := mul_le_mul_of_nonneg_left hj (sq_nonneg (l+2))
    linarith)

theorem mass_error (l i j di dj ei ej : ℝ) (hl : 1≤l)
    (hi : |di| ≤ ei) (hj : |dj| ≤ ej) :
    |massSq l (i+di) (j+dj)-massSq l i j| ≤
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by
  have hp : 0<2*l+3 := by linarith
  have hc : 0≤(l+1)^2*(l+2)^2/(2*l+3) := by positivity
  have he : massSq l (i+di) (j+dj)-massSq l i j =
      ((l+1)^2*(l+2)^2/(2*l+3))*(di-dj) := by unfold massSq; ring
  rw [he,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  have ht := abs_add_le di (-dj)
  rw [← sub_eq_add_neg,abs_neg] at ht
  exact ht.trans (by linarith)

theorem scale_error_sharp (l i j ei ej : ℝ) (hl : 1≤l) (hi : 0≤ei) (hj : 0≤ej) :
    |scaleSq l (i-ei) (j+ej)-scaleSq l i j| =
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by
  have he : scaleSq l (i-ei) (j+ej)-scaleSq l i j =
      ((l+1)^2*ei+(l+2)^2*ej)/(2*l+3) := by unfold scaleSq; ring
  rw [he,abs_of_nonneg (by positivity)]

theorem mass_error_sharp (l i j ei ej : ℝ) (hl : 1≤l) (hi : 0≤ei) (hj : 0≤ej) :
    |massSq l (i+ei) (j-ej)-massSq l i j| =
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by
  have he : massSq l (i+ei) (j-ej)-massSq l i j =
      (l+1)^2*(l+2)^2/(2*l+3)*(ei+ej) := by unfold massSq; ring
  rw [he,abs_of_nonneg (by positivity)]

/-- Relative finite-frequency error of the threshold ratio, using the actual positive square root. -/
theorem finite_ratio_error (x y eta : ℝ) (he0 : 0≤eta) (he1 : eta<1)
    (hx : |x| ≤ eta) (hy : |y| ≤ eta) :
    |Real.sqrt ((1+x)/(1+y))-1| ≤ Real.sqrt ((1+eta)/(1-eta))-1 := by
  rw [abs_le] at hx hy
  have hypos : 0<1+y := by linarith [hy.1]
  have hxpos : 0<1+x := by linarith [hx.1]
  have hmin : 0<1-eta := by linarith
  have hmax : 0<1+eta := by linarith
  have hu : (1+x)/(1+y)≤(1+eta)/(1-eta) :=
    (div_le_div_of_nonneg_right (by linarith [hx.2] : 1+x≤1+eta) hypos.le).trans
      (div_le_div_of_nonneg_left hmax.le hmin (by linarith [hy.1]))
  have hl : (1-eta)/(1+eta)≤(1+x)/(1+y) :=
    (div_le_div_of_nonneg_left hmin.le hypos (by linarith [hy.2])).trans
      (div_le_div_of_nonneg_right (by linarith [hx.1] : 1-eta≤1+x) hypos.le)
  have hU := Real.sqrt_le_sqrt hu
  have hL := Real.sqrt_le_sqrt hl
  have hA : 1≤Real.sqrt ((1+eta)/(1-eta)) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((1+eta)/(1-eta)) := Real.sqrt_le_sqrt ((le_div_iff₀ hmin).2 (by linarith))
  have hprod : Real.sqrt ((1+eta)/(1-eta))*Real.sqrt ((1-eta)/(1+eta))=1 := by
    rw [← Real.sqrt_mul (by positivity : 0≤(1+eta)/(1-eta))]
    have he : (1+eta)/(1-eta)*((1-eta)/(1+eta))=1 := by
      field_simp [ne_of_gt hmin,ne_of_gt hmax]
    rw [he,Real.sqrt_one]
  have hB : 1-Real.sqrt ((1-eta)/(1+eta))≤Real.sqrt ((1+eta)/(1-eta))-1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hA)
    have hc : 0<Real.sqrt ((1+eta)/(1-eta)) := by positivity
    apply (le_of_mul_le_mul_right _ hc)
    nlinarith [hprod,hh]
  apply abs_le.mpr
  constructor <;> linarith

end Manuscript15.EBInverseReconstruction

#print axioms Manuscript15.EBInverseReconstruction.invariant_from_threshold_ratio
#print axioms Manuscript15.EBInverseReconstruction.reconstruct_scaleSq
#print axioms Manuscript15.EBInverseReconstruction.reconstruct_massSq
#print axioms Manuscript15.EBInverseReconstruction.reconstruct_scale
#print axioms Manuscript15.EBInverseReconstruction.reconstruct_mass
#print axioms Manuscript15.EBInverseReconstruction.inverse_unique
#print axioms Manuscript15.EBInverseReconstruction.gamma_first
#print axioms Manuscript15.EBInverseReconstruction.first_three
#print axioms Manuscript15.EBInverseReconstruction.scale_error
#print axioms Manuscript15.EBInverseReconstruction.mass_error
#print axioms Manuscript15.EBInverseReconstruction.scale_error_sharp
#print axioms Manuscript15.EBInverseReconstruction.mass_error_sharp
#print axioms Manuscript15.EBInverseReconstruction.finite_ratio_error
