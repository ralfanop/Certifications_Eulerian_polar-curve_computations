import Mathlib

/-! Exact modal admittances in a straight homogeneous PEC lead.
The scalar mode algebra is not a construction of the transverse
spectral basis or a continuity theorem on the physical trace space. -/
noncomputable section
namespace Manuscript15.ExactModalAdmittance20261129

def teAdmittance (k : ℂ) : ℂ := -Complex.I*k
def tmAdmittance (ν : ℝ) (k : ℂ) : ℂ := -Complex.I*(ν:ℂ)^2/k

theorem tm_from_divergence (ν : ℝ) (k lam a b : ℂ)
    (hk : k ≠ 0) (hdisp : k^2+lam=(ν:ℂ)^2)
    (hdiv : Complex.I*k*b=lam*a) :
    -Complex.I*k*a+b=tmAdmittance ν k*a := by
  have hI := Complex.I_sq
  unfold tmAdmittance
  apply (mul_right_cancel₀ hk)
  rw [show (-Complex.I*(ν:ℂ)^2/k*a)*k=(-Complex.I*(ν:ℂ)^2)*a by field_simp]
  have hb : k*b= -Complex.I*lam*a := by
    linear_combination -Complex.I*hdiv + k*b*hI
  linear_combination -Complex.I*a*hdisp+hb

theorem te_propagating (k : ℝ) :
    teAdmittance (k:ℂ) = -Complex.I*(k:ℂ) := rfl

theorem tm_propagating (ν k : ℝ) (hk : k ≠ 0) :
    tmAdmittance ν (k:ℂ) = -Complex.I*(↑(ν^2/k):ℂ) := by
  push_cast
  unfold tmAdmittance
  ring

theorem te_evanescent (γ : ℝ) :
    teAdmittance (Complex.I*(γ:ℂ))=(γ:ℂ) := by
  unfold teAdmittance
  linear_combination -(γ:ℂ)*Complex.I_sq

theorem tm_evanescent (ν γ : ℝ) (hγ : γ ≠ 0) :
    tmAdmittance ν (Complex.I*(γ:ℂ))=-(↑(ν^2/γ):ℂ) := by
  unfold tmAdmittance
  push_cast
  have hc : (γ:ℂ) ≠ 0 := by exact_mod_cast hγ
  field_simp [Complex.I_ne_zero,hc]

theorem propagating_weights_positive (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) :
    0 < k ∧ 0 < ν^2/k := ⟨hk,by positivity⟩

theorem propagating_radiative_pairing (w : ℝ) (a : ℂ) (hw : 0 ≤ w) :
    (-Complex.I*(w:ℂ)*a*star a).im = -(w*‖a‖^2) := by
  rw [Complex.norm_def]
  have hs : 0 ≤ a.normSq := Complex.normSq_nonneg a
  have hsq := Real.sq_sqrt hs
  have ha : a*star a = (a.normSq:ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq,Complex.mul_re,Complex.mul_im] <;> ring
  rw [mul_assoc (-Complex.I*(w:ℂ)) a (star a),ha]
  simp [Complex.mul_im,Complex.mul_re,hsq]

theorem evanescent_pairing_real (w : ℝ) (a : ℂ) :
    ((w:ℂ)*a*star a).im=0 := by
  have ha : a*star a = (a.normSq:ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq,Complex.mul_re,Complex.mul_im] <;> ring
  rw [mul_assoc,ha]
  simp [Complex.mul_im]

end Manuscript15.ExactModalAdmittance20261129

#print axioms Manuscript15.ExactModalAdmittance20261129.tm_from_divergence
#print axioms Manuscript15.ExactModalAdmittance20261129.te_propagating
#print axioms Manuscript15.ExactModalAdmittance20261129.tm_propagating
#print axioms Manuscript15.ExactModalAdmittance20261129.te_evanescent
#print axioms Manuscript15.ExactModalAdmittance20261129.tm_evanescent
#print axioms Manuscript15.ExactModalAdmittance20261129.propagating_weights_positive
#print axioms Manuscript15.ExactModalAdmittance20261129.propagating_radiative_pairing
#print axioms Manuscript15.ExactModalAdmittance20261129.evanescent_pairing_real
