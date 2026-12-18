import SpecialImaginaryPoint.M14KreinDiskModel

/-! The actual complex disk action of the printed Krein model.
Explicit group multiplication, preservation of the positive line
and nonvanishing of the fractional-linear denominator. -/
noncomputable section
set_option maxHeartbeats 6000000
namespace Manuscript14.KreinMobiusAction
open Matrix Manuscript14.KreinDiskModel
def admissible (a b : ℂ) : Prop := Complex.normSq a-Complex.normSq b=1
def B (a b : ℂ) : Mat := !![a,star b;b,star a]
def denominator (a b p : ℂ) : ℂ := a+star b*p
def numerator (a b p : ℂ) : ℂ := b+star a*p
def mobius (a b p : ℂ) : ℂ := numerator a b p/denominator a b p

theorem a_nonzero (a b : ℂ) (h : admissible a b) : a≠0 := by
  intro ha
  unfold admissible at h
  rw [ha,Complex.normSq_zero] at h
  linarith [Complex.normSq_nonneg b]

theorem B_det (a b : ℂ) (h : admissible a b) : (B a b).det=1 := by
  unfold admissible at h
  rw [B,Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith

theorem B_preserves (a b : ℂ) (h : admissible a b) :
    (B a b).conjTranspose*KreinDiskModel.J*B a b=KreinDiskModel.J := by
  unfold admissible at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [B,KreinDiskModel.J,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith

theorem inverse_admissible (a b : ℂ) (h : admissible a b) : admissible (star a) (-b) := by
  simpa [admissible,Complex.star_def,Complex.normSq_conj,Complex.normSq_neg] using h

theorem B_inverse (a b : ℂ) (h : admissible a b) :
    B a b*B (star a) (-b)=1 := by
  unfold admissible at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [B,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.star_def,Complex.normSq_apply] at h ⊢ <;> nlinarith

theorem B_inverse_left (a b : ℂ) (h : admissible a b) :
    B (star a) (-b)*B a b=1 := by
  simpa using B_inverse (star a) (-b) (inverse_admissible a b h)

theorem norm_difference (a b p : ℂ) :
    Complex.normSq (denominator a b p)-Complex.normSq (numerator a b p)=
      (Complex.normSq a-Complex.normSq b)*(1-Complex.normSq p) := by
  simp [denominator,numerator,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.star_def]
  ring

theorem denominator_nonzero (a b : ℂ) (h : admissible a b) (p : Disk) :
    denominator a b p.val≠0 := by
  have he := norm_difference a b p.val
  unfold admissible at h
  rw [h,one_mul] at he
  intro hz
  rw [hz,Complex.normSq_zero] at he
  linarith [p.property,Complex.normSq_nonneg (numerator a b p.val)]

theorem mobius_den (a b : ℂ) (h : admissible a b) (p : Disk) :
    den (mobius a b p.val)=den p.val/Complex.normSq (denominator a b p.val) := by
  have hn : Complex.normSq (denominator a b p.val)≠0 :=
    fun he=>(denominator_nonzero a b h p) (Complex.normSq_eq_zero.mp he)
  unfold den mobius
  rw [Complex.normSq_div]
  have he := norm_difference a b p.val
  unfold admissible at h
  rw [h,one_mul] at he
  field_simp [hn]
  linarith

theorem mobius_mem (a b : ℂ) (h : admissible a b) (p : Disk) :
    Complex.normSq (mobius a b p.val)<1 := by
  have hn : 0<Complex.normSq (denominator a b p.val) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun he=>(denominator_nonzero a b h p) (Complex.normSq_eq_zero.mp he)))
  have hp : 0<den (mobius a b p.val) := by
    rw [mobius_den a b h p]
    exact div_pos (den_pos p) hn
  unfold den at hp
  linarith

def act (a b : ℂ) (h : admissible a b) (p : Disk) : Disk :=
  ⟨mobius a b p.val,mobius_mem a b h p⟩

theorem act_identity (p : Disk) : act 1 0 (by norm_num [admissible]) p=p := by
  apply Subtype.ext
  simp [act,mobius,denominator,numerator]

theorem act_zero (a b : ℂ) : mobius a b 0=b/a := by simp [mobius,denominator,numerator]

def productA (a b c d : ℂ) : ℂ := a*c+star b*d
def productB (a b c d : ℂ) : ℂ := b*c+star a*d

theorem product_matrix (a b c d : ℂ) :
    B a b*B c d=B (productA a b c d) (productB a b c d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,productA,productB,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem product_admissible (a b c d : ℂ) (h : admissible a b) (h' : admissible c d) :
    admissible (productA a b c d) (productB a b c d) := by
  have he : Complex.normSq (productA a b c d)-Complex.normSq (productB a b c d)=
    (Complex.normSq a-Complex.normSq b)*(Complex.normSq c-Complex.normSq d) := by
    simp [productA,productB,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.star_def]
    ring
  unfold admissible at *
  rw [he,h,h',one_mul]

theorem denominator_composition (a b c d p : ℂ) (hn : denominator c d p≠0) :
    denominator a b (mobius c d p)*denominator c d p=
      denominator (productA a b c d) (productB a b c d) p := by
  simp only [mobius,denominator,numerator,productA,productB] at *
  simp only [star_add,star_mul,star_star]
  rw [add_mul, mul_assoc,div_mul_cancel₀ _ hn]
  ring

theorem numerator_composition (a b c d p : ℂ) (hn : denominator c d p≠0) :
    numerator a b (mobius c d p)*denominator c d p=
      numerator (productA a b c d) (productB a b c d) p := by
  simp only [mobius,denominator,numerator,productA,productB] at *
  simp only [star_add,star_mul,star_star]
  rw [add_mul, mul_assoc,div_mul_cancel₀ _ hn]
  ring

theorem act_composition (a b c d : ℂ) (h : admissible a b) (h' : admissible c d) (p : Disk) :
    act a b h (act c d h' p)=act (productA a b c d) (productB a b c d)
      (product_admissible a b c d h h') p := by
  apply Subtype.ext
  change mobius a b (mobius c d p.val)=mobius (productA a b c d) (productB a b c d) p.val
  have hn := denominator_nonzero c d h' p
  have hm := denominator_nonzero a b h (act c d h' p)
  change denominator a b (mobius c d p.val)≠0 at hm
  change numerator a b (mobius c d p.val)/denominator a b (mobius c d p.val)=_
  conv_rhs => rw [mobius,← numerator_composition a b c d p.val hn,← denominator_composition a b c d p.val hn]
  field_simp [hn,hm]

private theorem inverse_productA (a b : ℂ) (h : admissible a b) : productA (star a) (-b) a b=1 := by
  unfold admissible at h
  apply Complex.ext <;> simp [productA,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at h ⊢ <;> nlinarith

private theorem inverse_productB (a b : ℂ) : productB (star a) (-b) a b=0 := by
  simp [productB] <;> ring

theorem act_inverse (a b : ℂ) (h : admissible a b) (p : Disk) :
    act (star a) (-b) (inverse_admissible a b h) (act a b h p)=p := by
  rw [act_composition]
  apply Subtype.ext
  change mobius (productA (star a) (-b) a b) (productB (star a) (-b) a b) p.val=p.val
  rw [inverse_productA a b h,inverse_productB]
  simp [mobius,denominator,numerator]

def positiveLine (p : ℂ) : Fin 2 → ℂ := ![1,p]

theorem line_transform (a b p : ℂ) (hn : denominator a b p≠0) :
    B a b *ᵥ positiveLine p=denominator a b p • positiveLine (mobius a b p) := by
  funext i
  fin_cases i
  · simp [B,positiveLine,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,denominator]
  · have he : denominator a b p*mobius a b p=numerator a b p := by unfold mobius; field_simp [hn]
    simpa [B,positiveLine,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,numerator] using he.symm

theorem positive_line_fixed (p : Disk) : sym p.val *ᵥ positiveLine p.val=positiveLine p.val := by
  have hn : (den p.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (den_pos p).ne'
  have he : (starRingEnd ℂ) p.val*p.val=(Complex.normSq p.val:ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  have hd : (den p.val : ℂ) = 1 - (Complex.normSq p.val : ℂ) := by
    simp [den]
  have hdg : (KreinDiskModel.diag p.val : ℂ) =
      (1 + (Complex.normSq p.val : ℂ)) / (den p.val : ℂ) := by
    unfold KreinDiskModel.diag
    push_cast <;> rfl
  have hs : star (off p.val) =
      2 * (starRingEnd ℂ) p.val / (den p.val : ℂ) := by
    change (starRingEnd ℂ) (off p.val) = _
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      calc
        (starRingEnd ℂ) (2 : ℂ) = (starRingEnd ℂ) (1 + 1) := by norm_num
        _ = 1 + 1 := by rw [map_add, map_one]
        _ = 2 := by norm_num
    simp [off, map_div₀, map_mul, Complex.star_def] <;> rw [htwo]
  have h₁ : (KreinDiskModel.diag p.val : ℂ) +
      -star (off p.val) * p.val = 1 := by
    rw [hdg, hs]
    field_simp [hn] <;> rw [hd] <;>
      first | linear_combination -2*he | linear_combination 2*he | ring
  have h₂ : off p.val + -(KreinDiskModel.diag p.val : ℂ) * p.val = p.val := by
    rw [off, hdg]
    field_simp [hn] <;> rw [hd] <;> ring
  funext i
  fin_cases i
  · simpa [sym,positiveLine,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h₁
  · simpa [sym,positiveLine,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h₂

theorem positive_line_transport (a b : ℂ) (h : admissible a b) (p : Disk) :
    sym (act a b h p).val *ᵥ (B a b *ᵥ positiveLine p.val)=
      B a b *ᵥ positiveLine p.val := by
  rw [line_transform a b p.val (denominator_nonzero a b h p),Matrix.mulVec_smul]
  change denominator a b p.val • (sym (act a b h p).val *ᵥ positiveLine (act a b h p).val)=_
  rw [positive_line_fixed]
  rfl

end Manuscript14.KreinMobiusAction

#print axioms Manuscript14.KreinMobiusAction.admissible
#print axioms Manuscript14.KreinMobiusAction.B
#print axioms Manuscript14.KreinMobiusAction.denominator
#print axioms Manuscript14.KreinMobiusAction.numerator
#print axioms Manuscript14.KreinMobiusAction.mobius
#print axioms Manuscript14.KreinMobiusAction.a_nonzero
#print axioms Manuscript14.KreinMobiusAction.B_det
#print axioms Manuscript14.KreinMobiusAction.B_preserves
#print axioms Manuscript14.KreinMobiusAction.inverse_admissible
#print axioms Manuscript14.KreinMobiusAction.B_inverse
#print axioms Manuscript14.KreinMobiusAction.B_inverse_left
#print axioms Manuscript14.KreinMobiusAction.norm_difference
#print axioms Manuscript14.KreinMobiusAction.denominator_nonzero
#print axioms Manuscript14.KreinMobiusAction.mobius_den
#print axioms Manuscript14.KreinMobiusAction.mobius_mem
#print axioms Manuscript14.KreinMobiusAction.act
#print axioms Manuscript14.KreinMobiusAction.act_identity
#print axioms Manuscript14.KreinMobiusAction.act_zero
#print axioms Manuscript14.KreinMobiusAction.productA
#print axioms Manuscript14.KreinMobiusAction.productB
#print axioms Manuscript14.KreinMobiusAction.product_matrix
#print axioms Manuscript14.KreinMobiusAction.product_admissible
#print axioms Manuscript14.KreinMobiusAction.denominator_composition
#print axioms Manuscript14.KreinMobiusAction.numerator_composition
#print axioms Manuscript14.KreinMobiusAction.act_composition
#print axioms Manuscript14.KreinMobiusAction.act_inverse
#print axioms Manuscript14.KreinMobiusAction.positiveLine
#print axioms Manuscript14.KreinMobiusAction.line_transform
#print axioms Manuscript14.KreinMobiusAction.positive_line_fixed
#print axioms Manuscript14.KreinMobiusAction.positive_line_transport
