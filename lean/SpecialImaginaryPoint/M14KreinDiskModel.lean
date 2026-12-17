import SpecialImaginaryPoint.V14122Krein
import SpecialImaginaryPoint.Section89Certificate

/-! M14, eq:krein-disk, eq:krein-mobius, eq:krein-product-spectrum.
Concrete complex disk parametrization of the positive fundamental
symmetries and their transvections. No classical classification theorem
is reproved; the identities are for the actual printed 2-by-2 model. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.KreinDiskModel
open Matrix
open scoped ComplexOrder
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def Disk := {p : ℂ // Complex.normSq p < 1}
def den (p : ℂ) : ℝ := 1-Complex.normSq p
def diag (p : ℂ) : ℝ := (1+Complex.normSq p)/den p
def off (p : ℂ) : ℂ := 2*p/(den p:ℂ)
def J : Mat := !![1,0;0,-1]
def sym (p : ℂ) : Mat := !![(diag p:ℂ),-star (off p);off p,-(diag p:ℂ)]
def transvection (p : ℂ) : Mat := sym p*J
def gram (p : ℂ) : Mat := J*sym p

theorem den_pos (p : Disk) : 0<den p.val := sub_pos.mpr p.property

theorem diag_pos (p : Disk) : 0<diag p.val :=
  div_pos (by linarith [Complex.normSq_nonneg p.val]) (den_pos p)

theorem diag_add_one (p : Disk) : diag p.val+1=2/den p.val := by
  unfold diag den
  have hn := (den_pos p).ne'
  unfold den at hn
  field_simp [hn]
  ring

theorem diag_sub_one (p : Disk) : diag p.val-1=2*Complex.normSq p.val/den p.val := by
  unfold diag den
  have hn := (den_pos p).ne'
  unfold den at hn
  field_simp [hn]
  ring

theorem off_normSq (p : Disk) : Complex.normSq (off p.val)=4*Complex.normSq p.val/den p.val^2 := by
  unfold off
  rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofReal]
  norm_num [pow_two]

theorem lorentz_identity (p : Disk) : diag p.val^2-Complex.normSq (off p.val)=1 := by
  rw [off_normSq]
  unfold diag
  field_simp [(den_pos p).ne']
  unfold den
  ring

theorem sym_involutive (p : Disk) : sym p.val*sym p.val=1 := by
  have h := lorentz_identity p
  have he : (diag p.val:ℂ)^2-star (off p.val)*off p.val=1 := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    first | simpa only [starRingEnd_apply, pow_two] using he | linear_combination he | ring

theorem sym_J_adjoint (p : ℂ) : (sym p).conjTranspose*J=J*sym p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym,J,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_succ]

theorem transvection_entries (p : ℂ) :
    transvection p=!![(diag p:ℂ),star (off p);off p,(diag p:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transvection,sym,J,Matrix.mul_apply,Fin.sum_univ_succ]

theorem gram_entries (p : ℂ) :
    gram p=!![(diag p:ℂ),-star (off p);-off p,(diag p:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,sym,J,Matrix.mul_apply,Fin.sum_univ_succ]

theorem transvection_hermitian (p : ℂ) : (transvection p).conjTranspose=transvection p := by
  rw [transvection_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem gram_hermitian (p : ℂ) : (gram p).conjTranspose=gram p := by
  rw [gram_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem transvection_det (p : Disk) : (transvection p.val).det=1 := by
  rw [transvection_entries,Matrix.det_fin_two]
  have h := lorentz_identity p
  apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith

theorem sym_det (p : Disk) : (sym p.val).det= -1 := by
  rw [sym,Matrix.det_fin_two]
  have h := lorentz_identity p
  apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith

theorem off_neg (p : ℂ) : off (-p)= -off p := by
  simp [off,den,Complex.normSq_neg,neg_div]

theorem diag_neg (p : ℂ) : diag (-p)=diag p := by
  simp [diag,den,Complex.normSq_neg]

theorem gram_transvection_neg (p : ℂ) : gram p=transvection (-p) := by
  rw [gram_entries,transvection_entries,off_neg,diag_neg]
  simp

theorem transvection_inverse (p : Disk) : transvection p.val*gram p.val=1 := by
  unfold transvection gram
  have hJ : J*J=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc J J, hJ,one_mul,sym_involutive p]

def recover (c : ℝ) (w : ℂ) : ℂ := w/(c+1:ℂ)

theorem recover_normSq (c : ℝ) (w : ℂ) :
    Complex.normSq (recover c w)=Complex.normSq w/(c+1)^2 := by
  unfold recover
  rw [Complex.normSq_div]
  have he : (c+1:ℂ)=((c+1:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.normSq_ofReal,pow_two]

theorem recover_mem (c : ℝ) (w : ℂ) (hc : 0<c) (h : c^2-Complex.normSq w=1) :
    Complex.normSq (recover c w)<1 := by
  rw [recover_normSq]
  apply (div_lt_iff₀ (by positivity : 0<(c+1)^2)).2
  nlinarith

theorem recover_diag (c : ℝ) (w : ℂ) (hc : 0<c) (h : c^2-Complex.normSq w=1) :
    diag (recover c w)=c := by
  have hn : c+1≠0 := by positivity
  have hd : den (recover c w)=2/(c+1) := by
    rw [den,recover_normSq]
    field_simp [hn]
    nlinarith
  unfold diag
  rw [hd,recover_normSq]
  field_simp [hn]
  nlinarith

theorem recover_off (c : ℝ) (w : ℂ) (hc : 0<c) (h : c^2-Complex.normSq w=1) :
    off (recover c w)=w := by
  have hn : c+1≠0 := by positivity
  have hd : den (recover c w)=2/(c+1) := by
    rw [den,recover_normSq]
    field_simp [hn]
    nlinarith
  have hc' : (c:ℂ)+1≠0 := by exact_mod_cast hn
  unfold off
  rw [hd]
  unfold recover
  push_cast
  field_simp [hc']

theorem recover_inverse (p : Disk) : recover (diag p.val) (off p.val)=p.val := by
  unfold recover
  have he : (diag p.val:ℂ)+1=((diag p.val+1:ℝ):ℂ) := by push_cast; rfl
  rw [he,diag_add_one]
  unfold off
  push_cast
  have hn : (den p.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (den_pos p).ne'
  field_simp [hn]

theorem sym_injective : Function.Injective (fun p : Disk=>sym p.val) := by
  intro p q h
  have hd := congrArg (fun M : Mat=>M 0 0) h
  have hw := congrArg (fun M : Mat=>M 1 0) h
  change (diag p.val:ℂ)=(diag q.val:ℂ) at hd
  change off p.val=off q.val at hw
  have hd' : diag p.val=diag q.val := Complex.ofReal_injective hd
  apply Subtype.ext
  rw [← recover_inverse p,← recover_inverse q,hd',hw]

theorem parametric_classification (c : ℝ) (w : ℂ) (hc : 0<c)
    (h : c^2-Complex.normSq w=1) :
    ∃! p : Disk, sym p.val=!![(c:ℂ),-star w;w,-(c:ℂ)] := by
  let p : Disk := ⟨recover c w,recover_mem c w hc h⟩
  have hp : sym p.val=!![(c:ℂ),-star w;w,-(c:ℂ)] := by
    change sym (recover c w)=_
    simp only [sym,recover_diag c w hc h,recover_off c w hc h]
  exact ⟨p,hp,fun q hq=>sym_injective (hq.trans hp.symm)⟩

def radial (p : ℂ) : ℝ := ‖p‖
def upper (p : ℂ) : ℝ := (1+radial p)/(1-radial p)
def lower (p : ℂ) : ℝ := (1-radial p)/(1+radial p)

theorem radial_lt_one (p : Disk) : radial p.val<1 := by
  have h := p.property
  rw [← Complex.sq_norm] at h
  unfold radial
  nlinarith [norm_nonneg p.val]

theorem upper_pos (p : Disk) : 0<upper p.val :=
  div_pos (by unfold radial; positivity) (sub_pos.mpr (radial_lt_one p))

theorem lower_pos (p : Disk) : 0<lower p.val :=
  div_pos (sub_pos.mpr (radial_lt_one p)) (by unfold radial; positivity)

theorem radial_product (p : Disk) : upper p.val*lower p.val=1 := by
  unfold upper lower
  field_simp [(sub_pos.mpr (radial_lt_one p)).ne',show 1+radial p.val≠0 by unfold radial; positivity]

theorem radial_sum (p : Disk) : upper p.val+lower p.val=2*diag p.val := by
  have hn := (den_pos p).ne'
  unfold upper lower diag radial den at *
  rw [← Complex.sq_norm] at hn ⊢
  field_simp [hn,show 1-‖p.val‖≠0 from (sub_pos.mpr (radial_lt_one p)).ne',
    show 1+‖p.val‖≠0 by positivity]
  ring

theorem characteristic (p : Disk) (y : ℂ) :
    (y • (1:Mat)-transvection p.val).det =
      (y-(upper p.val:ℂ))*(y-(lower p.val:ℂ)) := by
  have h := lorentz_identity p
  have he : (diag p.val:ℂ)^2-star (off p.val)*off p.val=1 := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith
  have hs := congrArg (fun x : ℝ=>(x:ℂ)) (radial_sum p)
  have hm := congrArg (fun x : ℝ=>(x:ℂ)) (radial_product p)
  push_cast at hs hm
  rw [transvection_entries,Matrix.det_fin_two]
  simp [Matrix.one_apply]
  change (y-(diag p.val:ℂ))*(y-(diag p.val:ℂ)) - (-star (off p.val))*(-off p.val) = _
  linear_combination he + y*hs-hm

theorem spectrum_exact (p : Disk) (y : ℂ) :
    (y • (1:Mat)-transvection p.val).det=0 ↔ y=(upper p.val:ℂ) ∨ y=(lower p.val:ℂ) := by
  rw [characteristic p,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem upper_ge_one (p : Disk) : 1≤upper p.val := by
  unfold upper
  apply (le_div_iff₀ (sub_pos.mpr (radial_lt_one p))).2
  unfold radial
  linarith [norm_nonneg p.val]

theorem lower_le_one (p : Disk) : lower p.val≤1 := by
  unfold lower
  apply (div_le_iff₀ (by unfold radial; positivity : 0<1+radial p.val)).2
  unfold radial
  linarith [norm_nonneg p.val]

theorem nonzero_gap (p : Disk) (hp : p.val≠0) : lower p.val<upper p.val := by
  have hr : 0<radial p.val := norm_pos_iff.mpr hp
  have h : 1<upper p.val := by
    unfold upper
    apply (lt_div_iff₀ (sub_pos.mpr (radial_lt_one p))).2
    linarith
  exact (lower_le_one p).trans_lt h

end Manuscript14.KreinDiskModel

#print axioms Manuscript14.KreinDiskModel.Disk
#print axioms Manuscript14.KreinDiskModel.den
#print axioms Manuscript14.KreinDiskModel.diag
#print axioms Manuscript14.KreinDiskModel.off
#print axioms Manuscript14.KreinDiskModel.J
#print axioms Manuscript14.KreinDiskModel.sym
#print axioms Manuscript14.KreinDiskModel.transvection
#print axioms Manuscript14.KreinDiskModel.gram
#print axioms Manuscript14.KreinDiskModel.den_pos
#print axioms Manuscript14.KreinDiskModel.diag_pos
#print axioms Manuscript14.KreinDiskModel.diag_add_one
#print axioms Manuscript14.KreinDiskModel.diag_sub_one
#print axioms Manuscript14.KreinDiskModel.off_normSq
#print axioms Manuscript14.KreinDiskModel.lorentz_identity
#print axioms Manuscript14.KreinDiskModel.sym_involutive
#print axioms Manuscript14.KreinDiskModel.sym_J_adjoint
#print axioms Manuscript14.KreinDiskModel.transvection_entries
#print axioms Manuscript14.KreinDiskModel.gram_entries
#print axioms Manuscript14.KreinDiskModel.transvection_hermitian
#print axioms Manuscript14.KreinDiskModel.gram_hermitian
#print axioms Manuscript14.KreinDiskModel.transvection_det
#print axioms Manuscript14.KreinDiskModel.sym_det
#print axioms Manuscript14.KreinDiskModel.off_neg
#print axioms Manuscript14.KreinDiskModel.diag_neg
#print axioms Manuscript14.KreinDiskModel.gram_transvection_neg
#print axioms Manuscript14.KreinDiskModel.transvection_inverse
#print axioms Manuscript14.KreinDiskModel.recover
#print axioms Manuscript14.KreinDiskModel.recover_normSq
#print axioms Manuscript14.KreinDiskModel.recover_mem
#print axioms Manuscript14.KreinDiskModel.recover_diag
#print axioms Manuscript14.KreinDiskModel.recover_off
#print axioms Manuscript14.KreinDiskModel.recover_inverse
#print axioms Manuscript14.KreinDiskModel.sym_injective
#print axioms Manuscript14.KreinDiskModel.parametric_classification
#print axioms Manuscript14.KreinDiskModel.radial
#print axioms Manuscript14.KreinDiskModel.upper
#print axioms Manuscript14.KreinDiskModel.lower
#print axioms Manuscript14.KreinDiskModel.radial_lt_one
#print axioms Manuscript14.KreinDiskModel.upper_pos
#print axioms Manuscript14.KreinDiskModel.lower_pos
#print axioms Manuscript14.KreinDiskModel.radial_product
#print axioms Manuscript14.KreinDiskModel.radial_sum
#print axioms Manuscript14.KreinDiskModel.characteristic
#print axioms Manuscript14.KreinDiskModel.spectrum_exact
#print axioms Manuscript14.KreinDiskModel.upper_ge_one
#print axioms Manuscript14.KreinDiskModel.lower_le_one
#print axioms Manuscript14.KreinDiskModel.nonzero_gap
