import Manuscript15.CreaseTerminalUniformRemainder20261201

noncomputable section
namespace Manuscript15.CreaseScaledLimit20261202
open Manuscript15.CreaseTerminalUniformRemainder20261201

def parameter (e l : ℝ) := Real.sqrt (1-80*l*e^2)
def scaled (e v l : ℝ) := 3*D (parameter e l) (e*v)/(20*e^4)
def limitValue (v l : ℝ) := v^4/40+6*l*v^2

theorem parameter_sq (e l : ℝ) (h : 0 ≤ 1-80*l*e^2) :
    parameter e l ^ 2 = 1-80*l*e^2 := Real.sq_sqrt h

theorem scaled_polynomial (e v l : ℝ) (he : e ≠ 0)
    (h : 0 ≤ 1-80*l*e^2) :
    3*target (parameter e l) (e*v)/(20*e^4)-limitValue v l =
      -4*l*e^2*v^4+200*l^2*e^4*v^4 := by
  unfold target limitValue
  rw [show parameter e l ^ 4 = (parameter e l ^ 2)^2 by ring, parameter_sq e l h]
  field_simp [he] <;> ring

theorem scaled_error (e v l C : ℝ) (he : 0 < e) (hC : 0 ≤ C)
    (h : 0 ≤ 1-80*l*e^2)
    (hr : |D (parameter e l) (e*v)-target (parameter e l) (e*v)| ≤ C* |e*v| ^6) :
    |scaled e v l-limitValue v l| ≤
      e^2*(4* |l| * |v| ^4+200*l^2*e^2* |v| ^4+3*C/20* |v| ^6) := by
  have hp := scaled_polynomial e v l he.ne' h
  have hrem : |3*(D (parameter e l) (e*v)-target (parameter e l) (e*v))/(20*e^4)| ≤
      3*C/20*e^2* |v| ^6 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      abs_of_pos (by positivity : 0 < 20*e^4)]
    apply (div_le_iff₀ (by positivity : 0 < 20*e^4)).2
    rw [abs_mul,abs_of_pos he,mul_pow] at hr
    calc
      _ ≤ 3*(C*(e^6* |v| ^6)) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have hsplit : scaled e v l-limitValue v l =
      3*(D (parameter e l) (e*v)-target (parameter e l) (e*v))/(20*e^4)+
      (-4*l*e^2*v^4+200*l^2*e^4*v^4) := by
    unfold scaled
    rw [← hp]
    ring
  rw [hsplit]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 3*C/20*e^2* |v| ^6+(|-4*l*e^2*v^4|+|200*l^2*e^4*v^4|) :=
      add_le_add hrem (abs_add_le _ _)
    _ = _ := by
      simp only [abs_mul,abs_pow,abs_neg,abs_of_pos he]
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 200), sq_abs]
      ring

theorem uniform_box (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∃ d A : ℝ, 0 < d ∧ 0 ≤ A ∧
      ∀ e v l : ℝ, 0 < e → e ≤ d → |v| ≤ R → |l| ≤ L →
        |scaled e v l-limitValue v l| ≤ A*e^2 := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := terminal_uniform_sixth 2 (by norm_num)
  let d := min 1 (min (δ/(R+1)) (1/(80*(L+1))))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,4*L*R^4+200*L^2*R^4+3*C/20*R^6,hd,by positivity,?_⟩
  intro e v l he hed hv hl
  have he1 : e ≤ 1 := hed.trans (min_le_left _ _)
  have heR : e ≤ δ/(R+1) := hed.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heL : e ≤ 1/(80*(L+1)) := hed.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprod := (le_div_iff₀ (by positivity : 0 < 80*(L+1))).1 heL
  have he2 : e^2 ≤ e := by nlinarith
  have hsmall : 80* |l| *e^2 ≤ 1 := by
    calc
      _ ≤ 80*L*e := by gcongr
      _ ≤ _ := by nlinarith
  have hab : |80*l*e^2| ≤ 1 := by
    simpa [abs_mul,abs_of_pos he] using hsmall
  have hrad : 0 ≤ 1-80*l*e^2 := by linarith [(abs_le.mp hab).2]
  have hk : parameter e l ≤ 2 := by
    unfold parameter
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith [(abs_le.mp hab).1])
      _ = _ := by norm_num
  have hu : |e*v| ≤ δ := by
    rw [abs_mul,abs_of_pos he]
    have h := (le_div_iff₀ (by positivity : 0 < R+1)).1 heR
    calc
      _ ≤ e*R := mul_le_mul_of_nonneg_left hv he.le
      _ ≤ _ := by nlinarith
  have hh := scaled_error e v l C he hC hrad
    (hr (parameter e l) (e*v) (Real.sqrt_nonneg _) hk hu)
  have hl2 : l^2 ≤ L^2 := by
    rw [← sq_abs l]
    gcongr
  have he22 : e^2 ≤ 1 := by nlinarith
  calc
    _ ≤ _ := hh
    _ ≤ e^2*(4*L*R^4+200*L^2*1*R^4+3*C/20*R^6) := by gcongr
    _ = _ := by ring

end Manuscript15.CreaseScaledLimit20261202
#print axioms Manuscript15.CreaseScaledLimit20261202.parameter_sq
#print axioms Manuscript15.CreaseScaledLimit20261202.scaled_polynomial
#print axioms Manuscript15.CreaseScaledLimit20261202.scaled_error
#print axioms Manuscript15.CreaseScaledLimit20261202.uniform_box
