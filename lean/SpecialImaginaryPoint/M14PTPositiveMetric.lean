import SpecialImaginaryPoint.M14PTSpectralResolution

/-! M14 Proposition 8.15: the actual normalized fundamental symmetry
and positive metric of the printed PT companion generator. The
signature witness is an explicit complete eigenbasis of the
indefinite matrix, with four real eigenvalues and their signs. -/
noncomputable section
set_option maxHeartbeats 6000000
namespace Manuscript14.PTPositiveMetric
open Matrix Manuscript14V14122Krein Manuscript14.PTSpectralResolution
open scoped ComplexOrder

def metric (g a : ℝ) : Mat := W g * Spt g a

theorem W_hermitian (g : ℝ) : (W g).conjTranspose = W g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, Matrix.conjTranspose_apply]

def parityBasis : Mat :=
  !![1,1,0,0;1,-1,0,0;0,0,1,1;0,0,1,-1]

def weights (g : ℝ) : Fin 4 → ℝ := ![g+1,g-1,1,-1]

theorem parityBasis_sq : parityBasis * parityBasis = (2:ℂ) • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [parityBasis, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem parityBasis_inverse :
    ((1/2:ℂ) • parityBasis) * parityBasis = 1 ∧
    parityBasis * ((1/2:ℂ) • parityBasis) = 1 := by
  constructor
  · rw [Matrix.smul_mul, parityBasis_sq, smul_smul]
    norm_num
  · rw [Matrix.mul_smul, parityBasis_sq, smul_smul]
    norm_num

theorem W_diagonalization (g : ℝ) :
    W g * parityBasis = parityBasis * Matrix.diagonal (fun i => (weights g i:ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, parityBasis, weights, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ] <;> ring

theorem g_lt_one (g a : ℝ) (h : PositiveBranch g a) : g < 1 := by
  have hg := h.1
  have ha := h.2.1
  have hf := h.2.2
  nlinarith [sq_pos_of_pos (show 0 < 2-a^2 by linarith)]

theorem weights_signs (g a : ℝ) (h : PositiveBranch g a) :
    0 < weights g 0 ∧ weights g 1 < 0 ∧
    0 < weights g 2 ∧ weights g 3 < 0 := by
  have hg := h.1
  have hg' := g_lt_one g a h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [weights] <;> linarith

theorem printed_symmetry (g a : ℝ) (h : PositiveBranch g a) :
    Spt g a =
      ((((2-a^2)/Real.sqrt 2 : ℝ):ℂ)⁻¹) •
        ((2:ℂ) • (H g a * H g a) - (2-(a:ℂ)^2) • (1:Mat)) := by
  rw [Spt, gap_exact g a h, numerator_identity] <;> rfl

theorem metric_positive (g a : ℝ) (h : PositiveBranch g a) :
    (metric g a).PosDef := by
  have hp : 0 < (Gap g a)⁻¹ := inv_pos.mpr (gap_pos g a h)
  have hp' := (normalized_gram_positive g a h).smul hp
  rw [metric, Spt, Matrix.mul_smul, ← Complex.ofReal_inv]
  exact hp'

theorem symmetry_indefinite_selfadjoint (g a : ℝ) (h : PositiveBranch g a) :
    (Spt g a).conjTranspose * W g = W g * Spt g a := by
  have he := (metric_positive g a h).isHermitian
  change (metric g a).conjTranspose = metric g a at he
  rw [metric, Matrix.conjTranspose_mul, W_hermitian] at he
  exact he

theorem generator_positive_selfadjoint (g a : ℝ) :
    (H g a).conjTranspose * metric g a = metric g a * H g a := by
  calc
    (H g a).conjTranspose * metric g a =
        ((H g a).conjTranspose * W g) * Spt g a := by simp [metric, mul_assoc]
    _ = (W g * H g a) * Spt g a := by rw [indefinite_adjoint]
    _ = W g * (Spt g a * H g a) := by rw [mul_assoc, Spt_commutes]
    _ = metric g a * H g a := by simp [metric, mul_assoc]

/-- The seven operator assertions of the printed proposition together
with the complete two-positive/two-negative diagonal signature witness.
The explicit normalization of Spt is certified by printed_symmetry. -/
theorem proposition_8_15 (g a : ℝ) (h : PositiveBranch g a) :
    (W g).conjTranspose = W g ∧
    W g * parityBasis = parityBasis * Matrix.diagonal (fun i => (weights g i:ℂ)) ∧
    ((1/2:ℂ) • parityBasis) * parityBasis = 1 ∧
    parityBasis * ((1/2:ℂ) • parityBasis) = 1 ∧
    (0 < weights g 0 ∧ weights g 1 < 0 ∧ 0 < weights g 2 ∧ weights g 3 < 0) ∧
    (H g a).conjTranspose * W g = W g * H g a ∧
    (∀ y : ℂ, (y • (1:Mat)-H g a).det =
      y^4 + ((a:ℂ)^2-2)*y^2+1-(g:ℂ)^2) ∧
    Spt g a * Spt g a = 1 ∧
    (Spt g a).conjTranspose * W g = W g * Spt g a ∧
    H g a * Spt g a = Spt g a * H g a ∧
    (metric g a).PosDef ∧
    (H g a).conjTranspose * metric g a = metric g a * H g a := by
  exact ⟨W_hermitian g, W_diagonalization g, parityBasis_inverse.1,
    parityBasis_inverse.2, weights_signs g a h, indefinite_adjoint g a,
    characteristic_determinant g a, Spt_square g a h,
    symmetry_indefinite_selfadjoint g a h, Spt_commutes g a,
    metric_positive g a h, generator_positive_selfadjoint g a⟩

end Manuscript14.PTPositiveMetric

#print axioms Manuscript14.PTPositiveMetric.metric
#print axioms Manuscript14.PTPositiveMetric.W_hermitian
#print axioms Manuscript14.PTPositiveMetric.parityBasis
#print axioms Manuscript14.PTPositiveMetric.weights
#print axioms Manuscript14.PTPositiveMetric.parityBasis_sq
#print axioms Manuscript14.PTPositiveMetric.parityBasis_inverse
#print axioms Manuscript14.PTPositiveMetric.W_diagonalization
#print axioms Manuscript14.PTPositiveMetric.g_lt_one
#print axioms Manuscript14.PTPositiveMetric.weights_signs
#print axioms Manuscript14.PTPositiveMetric.printed_symmetry
#print axioms Manuscript14.PTPositiveMetric.metric_positive
#print axioms Manuscript14.PTPositiveMetric.symmetry_indefinite_selfadjoint
#print axioms Manuscript14.PTPositiveMetric.generator_positive_selfadjoint
#print axioms Manuscript14.PTPositiveMetric.proposition_8_15
