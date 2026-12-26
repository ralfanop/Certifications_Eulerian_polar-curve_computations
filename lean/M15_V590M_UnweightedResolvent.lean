import M15_V590M_RealSelfAdjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def shiftC : ℝ := d.generator.C*(1+4*|c.re|)+1

def baseInverse : HC →L[ℂ] HC :=
  resolventC (d.generator.potential c.re) (d.generator.C*(1+4*|c.re|))
    (d.generator.potential_cont c.re) (d.generator.potential_bound c.re)

theorem baseInverse_selfadjoint : IsSelfAdjoint d.baseInverse :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun f g => (resolventC_symm _ _ _ _ f g).symm)

def baseDomain (f : HC) : d.realPhysicalH.domain :=
  resolventDomainC (d.generator.potential c.re) (d.generator.C*(1+4*|c.re|))
    (d.generator.potential_cont c.re) (d.generator.potential_bound c.re) f

theorem baseDomain_val (f : HC) : (d.baseDomain f).val = d.baseInverse f := rfl

theorem baseDomain_action (f : HC) : d.realPhysicalH (d.baseDomain f) = f-(d.shiftC:ℂ) • d.baseInverse f :=
  schrodingerC_resolvent _ _ _ _ f

theorem baseInverse_left (u : d.realPhysicalH.domain) :
    d.baseInverse (d.realPhysicalH u+(d.shiftC:ℂ) • u.val) = u.val :=
  schrodingerC_shift_left_inverse _ _ _ _ u

def shiftFactor (z : ℂ) : HC →L[ℂ] HC :=
  1-((d.shiftC:ℂ)+z) • d.baseInverse

theorem shiftFactor_unit {z : ℂ} (hz : z.im ≠ 0) : IsUnit (d.shiftFactor z) := by
  let ζ := (d.shiftC:ℂ)+z
  have hζim : ζ.im ≠ 0 := by simpa [ζ] using hz
  have hζ : ζ ≠ 0 := fun h => hζim (by rw [h]; simp)
  have hi : ζ⁻¹.im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hζim) (Complex.normSq_pos.mpr hζ).ne'
  have h : IsUnit (algebraMap ℂ (HC →L[ℂ] HC) ζ⁻¹-d.baseInverse) := by
    by_contra hn
    exact hi (d.baseInverse_selfadjoint.im_eq_zero_of_mem_spectrum (spectrum.mem_iff.mpr hn))
  have h' := h.smul (Units.mk0 ζ hζ)
  change IsUnit (ζ • (algebraMap ℂ (HC →L[ℂ] HC) ζ⁻¹ - d.baseInverse)) at h'
  rw [Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,mul_inv_cancel₀ hζ,one_smul] at h'
  exact h'

def shiftUnit {z : ℂ} (hz : z.im ≠ 0) : (HC →L[ℂ] HC)ˣ := (d.shiftFactor_unit hz).unit

theorem shiftUnit_val {z : ℂ} (hz : z.im ≠ 0) : (d.shiftUnit hz : HC →L[ℂ] HC) = d.shiftFactor z :=
  (d.shiftFactor_unit hz).unit_spec

def physicalResolvent {z : ℂ} (hz : z.im ≠ 0) : HC →L[ℂ] HC :=
  d.baseInverse * (↑((d.shiftUnit hz)⁻¹) : HC →L[ℂ] HC)

theorem physicalResolvent_right {z : ℂ} (hz : z.im ≠ 0) (f : HC) :
    ∃ u : d.realPhysicalH.domain, u.val=d.physicalResolvent hz f ∧
      d.realPhysicalH u-z • u.val=f := by
  let g := (↑((d.shiftUnit hz)⁻¹) : HC →L[ℂ] HC) f
  refine ⟨d.baseDomain g,rfl,?_⟩
  have h : d.shiftFactor z g = f := by
    rw [← d.shiftUnit_val hz]
    change ((d.shiftUnit hz : HC →L[ℂ] HC) * (↑((d.shiftUnit hz)⁻¹) : HC →L[ℂ] HC)) f = f
    rw [← Units.val_mul,mul_inv_cancel]
    rfl
  rw [d.baseDomain_action,d.baseDomain_val]
  change g-(d.shiftC:ℂ) • d.baseInverse g-z • d.baseInverse g=f
  rw [shiftFactor,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,add_smul] at h
  exact (sub_sub _ _ _).trans h

theorem physicalResolvent_left {z : ℂ} (hz : z.im ≠ 0) (u : d.realPhysicalH.domain) :
    d.physicalResolvent hz (d.realPhysicalH u-z • u.val)=u.val := by
  let g := d.realPhysicalH u+(d.shiftC:ℂ) • u.val
  have hg := d.baseInverse_left u
  change d.baseInverse g=u.val at hg
  have h : d.shiftFactor z g = d.realPhysicalH u-z • u.val := by
    rw [shiftFactor,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,hg,add_smul]
    dsimp [g]
    abel
  rw [← h,physicalResolvent,ContinuousLinearMap.mul_apply,← d.shiftUnit_val hz]
  have he : ((↑((d.shiftUnit hz)⁻¹) : HC →L[ℂ] HC) * (d.shiftUnit hz : HC →L[ℂ] HC)) g = g := by
    rw [← Units.val_mul,inv_mul_cancel]
    rfl
  change d.baseInverse (((↑((d.shiftUnit hz)⁻¹) : HC →L[ℂ] HC) * (d.shiftUnit hz : HC →L[ℂ] HC)) g) = _
  rw [he,hg]

theorem actualResolvent_right {z : ℂ} (hc : c.im=0) (hz : z.im ≠ 0) (f : HC) :
    ∃ u : d.physicalH.domain, u.val=d.physicalResolvent hz f ∧ d.physicalH u-z • u.val=f := by
  rw [d.physicalH_real_eq hc]
  exact d.physicalResolvent_right hz f

theorem actualResolvent_left {z : ℂ} (hc : c.im=0) (hz : z.im ≠ 0) (u : d.physicalH.domain) :
    d.physicalResolvent hz (d.physicalH u-z • u.val)=u.val := by
  have h := d.physicalH_real_eq hc
  revert u
  rw [h]
  exact d.physicalResolvent_left hz

end M15.Normalized.ComplexGeometry.CentralData
