import SpecialImaginaryPoint.V14122Krein
import SpecialImaginaryPoint.QuarticResidueCertificate

/-! M14 eq:krein-pt-S through eq:krein-pt-ratio. Construct the
spectral projectors of the actual companion matrix using its already
certified quadratic numerator. The positive branch is explicit.
No abstract spectral theorem is reproved. -/
noncomputable section
set_option maxHeartbeats 6000000
namespace Manuscript14.PTSpectralResolution
open Matrix Manuscript14V14122Krein
open scoped ComplexOrder
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
def Gap (g a : ℝ) : ℝ := Real.sqrt (dd g a)
def Center (a : ℝ) : ℝ := 2-a^2
def PositiveBranch (g a : ℝ) : Prop := 0<g ∧ a^2<2 ∧ g^2=1-(2-a^2)^2/8
def Spt (g a : ℝ) : Mat := ((Gap g a:ℂ)⁻¹) • N g a
def Pplus (g a : ℝ) : Mat := (1/2:ℂ) • (1+Spt g a)
def Pminus (g a : ℝ) : Mat := (1/2:ℂ) • (1-Spt g a)
def Eplus (g a : ℝ) : ℝ := (Center a+Gap g a)/2
def Eminus (g a : ℝ) : ℝ := (Center a-Gap g a)/2

theorem gap_exact (g a : ℝ) (h : PositiveBranch g a) :
    Gap g a=Center a/Real.sqrt 2 := by
  have hc : 0<Center a := sub_pos.mpr h.2.1
  unfold Gap dd
  have hc' : 0 ≤ 2-a^2 := hc.le
  rw [discriminant_scale g a h.2.2,Real.sqrt_div (sq_nonneg (2-a^2)),Real.sqrt_sq hc'] <;> rfl

theorem gap_pos (g a : ℝ) (h : PositiveBranch g a) : 0<Gap g a := by
  rw [gap_exact g a h]
  exact div_pos (sub_pos.mpr h.2.1) (by positivity)

theorem gap_sq (g a : ℝ) (h : PositiveBranch g a) : Gap g a^2=dd g a := by
  unfold Gap
  apply Real.sq_sqrt
  unfold dd
  rw [discriminant_scale g a h.2.2]
  positivity

theorem gap_lt_center (g a : ℝ) (h : PositiveBranch g a) : Gap g a<Center a := by
  rw [gap_exact g a h]
  have hs : 1<Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  apply (div_lt_iff₀ (by positivity : 0<Real.sqrt 2)).2
  have hc : 0<Center a := sub_pos.mpr h.2.1
  nlinarith [mul_pos hc (sub_pos.mpr hs)]

theorem Eminus_pos (g a : ℝ) (h : PositiveBranch g a) : 0<Eminus g a := by
  unfold Eminus
  linarith [gap_lt_center g a h]

theorem Eplus_pos (g a : ℝ) (h : PositiveBranch g a) : 0<Eplus g a := by
  unfold Eplus
  linarith [gap_pos g a h,show 0<Center a from sub_pos.mpr h.2.1]

theorem E_order (g a : ℝ) (h : PositiveBranch g a) : Eminus g a<Eplus g a := by
  unfold Eplus Eminus
  linarith [gap_pos g a h]

theorem E_sum (g a : ℝ) : Eplus g a+Eminus g a=Center a := by unfold Eplus Eminus; ring

theorem E_product (g a : ℝ) (h : PositiveBranch g a) :
    Eplus g a*Eminus g a=1-g^2 := by
  have he := gap_sq g a h
  unfold dd at he
  unfold Eplus Eminus Center
  nlinarith

theorem Spt_square (g a : ℝ) (h : PositiveBranch g a) : Spt g a*Spt g a=1 := by
  have hn : (Gap g a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (gap_pos g a h).ne'
  have he : (Gap g a:ℂ)^2=4*(g:ℂ)^2+(a:ℂ)^4-4*(a:ℂ)^2 := by
    have hs := gap_sq g a h
    unfold dd at hs
    exact_mod_cast hs
  unfold Spt
  rw [Matrix.smul_mul,Matrix.mul_smul,numerator_square,← he,smul_smul,smul_smul]
  have hh : (Gap g a:ℂ)⁻¹*(Gap g a:ℂ)⁻¹*(Gap g a:ℂ)^2=1 := by field_simp [hn]
  rw [hh,one_smul]

theorem Spt_commutes (g a : ℝ) : H g a*Spt g a=Spt g a*H g a := by
  unfold Spt
  rw [Matrix.mul_smul,Matrix.smul_mul,numerator_identity]
  simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem projection_sum (g a : ℝ) : Pplus g a+Pminus g a=1 := by
  unfold Pplus Pminus
  rw [← smul_add]
  have he : (1:Mat)+Spt g a+(1-Spt g a)=2 • (1:Mat) := by abel
  rw [he,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

theorem plus_idempotent (g a : ℝ) (h : PositiveBranch g a) :
    Pplus g a*Pplus g a=Pplus g a := by
  unfold Pplus
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,Spt_square g a h]
  have he : (1:Mat)+Spt g a+(Spt g a+1)=2 • (1+Spt g a) := by abel
  rw [he,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

theorem minus_idempotent (g a : ℝ) (h : PositiveBranch g a) :
    Pminus g a*Pminus g a=Pminus g a := by
  unfold Pminus
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Spt_square g a h]
  have he : (1:Mat)-Spt g a-(Spt g a-1)=2 • (1-Spt g a) := by abel
  rw [he,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  norm_num

theorem plus_minus_zero (g a : ℝ) (h : PositiveBranch g a) :
    Pplus g a*Pminus g a=0 := by
  unfold Pplus Pminus
  rw [Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.add_mul,Matrix.mul_sub,one_mul,mul_one,Spt_square g a h]
  rw [add_comm (1:Mat) (Spt g a),sub_self,smul_zero,smul_zero]

theorem minus_plus_zero (g a : ℝ) (h : PositiveBranch g a) :
    Pminus g a*Pplus g a=0 := by
  unfold Pplus Pminus
  rw [Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.sub_mul,Matrix.mul_add,one_mul,mul_one,Spt_square g a h]
  have he : (1:Mat)-Spt g a+(Spt g a-1)=0 := by abel
  rw [he,smul_zero,smul_zero]

theorem plus_commutes (g a : ℝ) : H g a*Pplus g a=Pplus g a*H g a := by
  unfold Pplus
  simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Spt_commutes]

theorem minus_commutes (g a : ℝ) : H g a*Pminus g a=Pminus g a*H g a := by
  unfold Pminus
  simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Spt_commutes]

theorem characteristic_factor (g a : ℝ) (h : PositiveBranch g a) (y : ℂ) :
    (y • (1:Mat)-H g a).det=(y^2-(Eplus g a:ℂ))*(y^2-(Eminus g a:ℂ)) := by
  rw [characteristic_determinant]
  have he := congrArg (fun x : ℝ=>(x:ℂ)) (E_sum g a)
  have hp := congrArg (fun x : ℝ=>(x:ℂ)) (E_product g a h)
  unfold Center at he
  push_cast at he hp
  linear_combination y^2*he-hp

def freqPlus (g a : ℝ) : ℝ := Real.sqrt (Eplus g a)
def freqMinus (g a : ℝ) : ℝ := Real.sqrt (Eminus g a)

theorem freqPlus_sq (g a : ℝ) (h : PositiveBranch g a) :
    freqPlus g a^2=Eplus g a := Real.sq_sqrt (Eplus_pos g a h).le

theorem freqMinus_sq (g a : ℝ) (h : PositiveBranch g a) :
    freqMinus g a^2=Eminus g a := Real.sq_sqrt (Eminus_pos g a h).le

theorem freq_order (g a : ℝ) (h : PositiveBranch g a) :
    0<freqMinus g a ∧ freqMinus g a<freqPlus g a := by
  exact ⟨Real.sqrt_pos.2 (Eminus_pos g a h),Real.sqrt_lt_sqrt (Eminus_pos g a h).le (E_order g a h)⟩

theorem freq_ratio (g a : ℝ) (h : PositiveBranch g a) :
    freqPlus g a=(1+Real.sqrt 2)*freqMinus g a := by
  have hp := freqPlus_sq g a h
  have hm := freqMinus_sq g a h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hd := gap_exact g a h
  have hn : Real.sqrt 2≠0 := by positivity
  have he : Eplus g a=(1+Real.sqrt 2)^2*Eminus g a := by
    unfold Eplus Eminus
    rw [hd]
    have haux : (1+Real.sqrt 2)^2*(Real.sqrt 2-1)=Real.sqrt 2+1 := by
      linear_combination (Real.sqrt 2+1)*hs
    calc
      (Center a+Center a/Real.sqrt 2)/2 = Center a*(Real.sqrt 2+1)/(2*Real.sqrt 2) := by field_simp [hn] <;> ring
      _ = Center a*((1+Real.sqrt 2)^2*(Real.sqrt 2-1))/(2*Real.sqrt 2) := by rw [haux]
      _ = _ := by field_simp [hn] <;> ring
  have hsq : freqPlus g a^2=((1+Real.sqrt 2)*freqMinus g a)^2 := by
    rw [mul_pow,hp,hm,he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1|h2
  · exact h1
  · have hf := (freq_order g a h).1
    have hf' := (freq_order g a h).2
    have hh : 0<(1+Real.sqrt 2)*freqMinus g a := by positivity
    linarith

theorem four_roots (g a : ℝ) (h : PositiveBranch g a) (y : ℂ) :
    (y • (1:Mat)-H g a).det=0 ↔
      y=(freqPlus g a:ℂ) ∨ y=-(freqPlus g a:ℂ) ∨
        y=(freqMinus g a:ℂ) ∨ y=-(freqMinus g a:ℂ) := by
  rw [characteristic_factor g a h,mul_eq_zero]
  have hp : (freqPlus g a:ℂ)^2=(Eplus g a:ℂ) := by exact_mod_cast freqPlus_sq g a h
  have hm : (freqMinus g a:ℂ)^2=(Eminus g a:ℂ) := by exact_mod_cast freqMinus_sq g a h
  rw [← hp,← hm,sub_eq_zero,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg]
  tauto

theorem normalized_gram_positive (g a : ℝ) (h : PositiveBranch g a) :
    (W g*N g a).PosDef := gram_positive g a h.1 h.2.1 h.2.2

theorem numerator_spectral_split (g a : ℝ) :
    N g a=(2:ℂ) • (H g a*H g a)-(Center a:ℂ) • (1:Mat) := by
  rw [numerator_identity]
  simp [Center]

end Manuscript14.PTSpectralResolution

#print axioms Manuscript14.PTSpectralResolution.Gap
#print axioms Manuscript14.PTSpectralResolution.Center
#print axioms Manuscript14.PTSpectralResolution.PositiveBranch
#print axioms Manuscript14.PTSpectralResolution.Spt
#print axioms Manuscript14.PTSpectralResolution.Pplus
#print axioms Manuscript14.PTSpectralResolution.Pminus
#print axioms Manuscript14.PTSpectralResolution.Eplus
#print axioms Manuscript14.PTSpectralResolution.Eminus
#print axioms Manuscript14.PTSpectralResolution.gap_exact
#print axioms Manuscript14.PTSpectralResolution.gap_pos
#print axioms Manuscript14.PTSpectralResolution.gap_sq
#print axioms Manuscript14.PTSpectralResolution.gap_lt_center
#print axioms Manuscript14.PTSpectralResolution.Eminus_pos
#print axioms Manuscript14.PTSpectralResolution.Eplus_pos
#print axioms Manuscript14.PTSpectralResolution.E_order
#print axioms Manuscript14.PTSpectralResolution.E_sum
#print axioms Manuscript14.PTSpectralResolution.E_product
#print axioms Manuscript14.PTSpectralResolution.Spt_square
#print axioms Manuscript14.PTSpectralResolution.Spt_commutes
#print axioms Manuscript14.PTSpectralResolution.projection_sum
#print axioms Manuscript14.PTSpectralResolution.plus_idempotent
#print axioms Manuscript14.PTSpectralResolution.minus_idempotent
#print axioms Manuscript14.PTSpectralResolution.plus_minus_zero
#print axioms Manuscript14.PTSpectralResolution.minus_plus_zero
#print axioms Manuscript14.PTSpectralResolution.plus_commutes
#print axioms Manuscript14.PTSpectralResolution.minus_commutes
#print axioms Manuscript14.PTSpectralResolution.characteristic_factor
#print axioms Manuscript14.PTSpectralResolution.freqPlus
#print axioms Manuscript14.PTSpectralResolution.freqMinus
#print axioms Manuscript14.PTSpectralResolution.freqPlus_sq
#print axioms Manuscript14.PTSpectralResolution.freqMinus_sq
#print axioms Manuscript14.PTSpectralResolution.freq_order
#print axioms Manuscript14.PTSpectralResolution.freq_ratio
#print axioms Manuscript14.PTSpectralResolution.four_roots
#print axioms Manuscript14.PTSpectralResolution.normalized_gram_positive
#print axioms Manuscript14.PTSpectralResolution.numerator_spectral_split
