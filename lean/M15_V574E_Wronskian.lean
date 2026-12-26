import M15_V574E_Physical

/-! Actual ordinary-coordinate Jost solutions and the constant Wronskian
for every nonzero complex wave number in the closed upper half-plane. -/
noncomputable section
set_option maxHeartbeats 2500000
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (physicalPotential physicalPotential_even)
variable (k : UpperWave) (base : Profile)

def rightJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
    expPhase (Complex.I*k.q) x*solution k base σ z x

def leftJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := rightJost k base σ z (-x)

theorem rightJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (rightJost k base σ z) (expPhase (Complex.I*k.q) x *
      (Complex.I*k.q*solution k base σ z x + deriv (solution k base σ z) x)) x := by
  have hm := solution_deriv k base σ z x
  rw [← hm.deriv] at hm
  convert (expPhase_deriv (Complex.I*k.q) x).mul hm using 1
  ring

theorem rightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (rightJost k base σ z))
      ((physicalPotential base σ z x-k.q^2)*rightJost k base σ z x) x := by
  rw [show deriv (rightJost k base σ z) = fun y => expPhase (Complex.I*k.q) y *
    (Complex.I*k.q*solution k base σ z y + deriv (solution k base σ z) y) from
    funext fun y => (rightJost_deriv k base σ z y).deriv]
  have hm := solution_deriv k base σ z x
  rw [← hm.deriv] at hm
  have h2 := solution_second_deriv k base σ z x
  convert (expPhase_deriv (Complex.I*k.q) x).mul ((hm.const_mul (Complex.I*k.q)).add h2) using 1
  unfold rightJost source
  linear_combination (-expPhase (Complex.I*k.q) x * solution k base σ z x*k.q^2) * Complex.I_mul_I

theorem leftJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (leftJost k base σ z) (-deriv (rightJost k base σ z) (-x)) x := by
  have h := rightJost_deriv k base σ z (-x)
  rw [← h.deriv] at h
  convert h.scomp x (hasDerivAt_neg x) using 1
  simp

theorem leftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (leftJost k base σ z))
      ((physicalPotential base σ z x-k.q^2)*leftJost k base σ z x) x := by
  rw [show deriv (leftJost k base σ z) = fun y => -deriv (rightJost k base σ z) (-y) from
    funext fun y => (leftJost_deriv k base σ z y).deriv]
  convert (((rightJost_ode k base σ z (-x)).scomp x (hasDerivAt_neg x)).neg) using 1
  rw [physicalPotential_even]
  simp [leftJost]

def wronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
    leftJost k base σ z x * deriv (rightJost k base σ z) x -
      deriv (leftJost k base σ z) x * rightJost k base σ z x

theorem wronskian_deriv_zero (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (wronskian k base σ z) 0 x := by
  have hr := rightJost_deriv k base σ z x
  rw [← hr.deriv] at hr
  have hl := leftJost_deriv k base σ z x
  rw [← hl.deriv] at hl
  convert (hl.mul (rightJost_ode k base σ z x)).sub ((leftJost_ode k base σ z x).mul hr) using 1
  ring

theorem wronskian_constant (σ : ℝ) (z : ℂ) :
    wronskian k base σ z = fun _ => wronskian k base σ z 0 := by
  refine eq_of_fderiv_eq (g := fun _ => wronskian k base σ z 0)
    (fun x => (wronskian_deriv_zero k base σ z x).differentiableAt)
    (differentiable_const _) ?_ (0:ℝ) rfl
  intro x
  rw [(wronskian_deriv_zero k base σ z x).hasFDerivAt.fderiv,fderiv_const]
  ext
  simp

theorem solution_deriv_top (σ : ℝ) (z : ℂ) :
    Tendsto (deriv (solution k base σ z)) atTop (𝓝 0) := by
  rw [show deriv (solution k base σ z) = fun y => -complexModulated k (source k base σ z) y from
    funext fun y => (solution_deriv k base σ z y).deriv]
  simpa using (complexModulated_top k _ (source_integrable k base σ z)).neg

theorem solution_incoming_combination (σ : ℝ) (z : ℂ) (x : ℝ) :
    2*Complex.I*k.q*solution k base σ z x + deriv (solution k base σ z) x =
      2*Complex.I*k.q-rightTail (source k base σ z) x := by
  rw [solution_tails k base σ z x,(solution_deriv k base σ z x).deriv]
  field_simp [k.nonzero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem wronskian_incoming (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian k base σ z x =
      solution k base σ z x*(2*Complex.I*k.q-rightTail (source k base σ z) (-x)) +
        solution k base σ z (-x)*deriv (solution k base σ z) x := by
  unfold wronskian
  rw [(leftJost_deriv k base σ z x).deriv,(rightJost_deriv k base σ z x).deriv,
    (rightJost_deriv k base σ z (-x)).deriv]
  unfold leftJost rightJost
  rw [← solution_incoming_combination k base σ z (-x)]
  calc
    _ = (expPhase (Complex.I*k.q) (-x)*expPhase (Complex.I*k.q) x)*
      (solution k base σ z x*(2*Complex.I*k.q*solution k base σ z (-x)+
       deriv (solution k base σ z) (-x)) +
       solution k base σ z (-x)*deriv (solution k base σ z) x) := by ring
    _ = _ := by rw [expPhase_opposite,one_mul]

theorem wronskian_limit (σ : ℝ) (z : ℂ) :
    Tendsto (wronskian k base σ z) atTop (𝓝 (2*Complex.I*k.q*amplitude k base σ z)) := by
  have h1 := (solution_normalized k base σ z).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℂ)*Complex.I*k.q) atTop (𝓝 (2*Complex.I*k.q))).sub
      (rightTail_neg_top _ (source_integrable k base σ z)))
  have h2 : Tendsto (fun x => solution k base σ z (-x) *
      deriv (solution k base σ z) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := ∑' n : ℕ, (scaledBound k σ z*base.measure.real univ)^n/(n.factorial:ℝ)
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp (solution_deriv_top k base σ z)).const_mul B
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun x => B*‖deriv (solution k base σ z) x‖) ?_ ?_
    · intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (solution_bound k base σ z (-x)) (norm_nonneg _)
    · simpa only [mul_zero] using ht
  have ht := h1.add h2
  simp only [one_mul,add_zero] at ht
  rw [amplitude_source]
  have he : 2*Complex.I*k.q*(1+(Complex.I/(2*k.q))*(∫ y, source k base σ z y)) =
      2*Complex.I*k.q - ∫ y, source k base σ z y := by
    field_simp [k.nonzero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  exact ht.congr fun x => (wronskian_incoming k base σ z x).symm

theorem wronskian_identity (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian k base σ z x = 2*Complex.I*k.q*determinant k base σ z := by
  rw [determinant_eq_amplitude]
  have h := wronskian_limit k base σ z
  rw [wronskian_constant] at h ⊢
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem determinant_center (σ : ℝ) (z : ℂ) :
    determinant k base σ z = rightJost k base σ z 0*deriv (rightJost k base σ z) 0/(Complex.I*k.q) := by
  have h := wronskian_identity k base σ z 0
  unfold wronskian at h
  rw [(leftJost_deriv k base σ z 0).deriv] at h
  simp only [leftJost,neg_zero] at h
  apply (eq_div_iff (mul_ne_zero Complex.I_ne_zero k.nonzero)).mpr
  linear_combination -h/2

theorem determinant_zero_iff_wronskian (σ : ℝ) (z : ℂ) (x : ℝ) :
    determinant k base σ z = 0 ↔ wronskian k base σ z x = 0 := by
  rw [wronskian_identity,mul_eq_zero]
  simp [k.nonzero,Complex.I_ne_zero]

theorem determinant_zero_iff_throat (σ : ℝ) (z : ℂ) :
    determinant k base σ z = 0 ↔ rightJost k base σ z 0 = 0 ∨ deriv (rightJost k base σ z) 0 = 0 := by
  rw [determinant_center,div_eq_zero_iff,mul_eq_zero]
  simp [k.nonzero,Complex.I_ne_zero]

theorem rightJost_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (Complex.I*k.q) (-x)*rightJost k base σ z x) atTop (𝓝 1) := by
  have he : ∀ x, expPhase (Complex.I*k.q) (-x)*rightJost k base σ z x = solution k base σ z x := by
    intro x
    unfold rightJost
    rw [← mul_assoc,expPhase_opposite,one_mul]
  exact (solution_normalized k base σ z).congr (fun x => (he x).symm)

theorem leftJost_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (Complex.I*k.q) (-x)*leftJost k base σ z (-x)) atTop (𝓝 1) := by
  simpa only [leftJost,neg_neg] using rightJost_normalized k base σ z

theorem transmission_identity (σ : ℝ) (z : ℂ) (x : ℝ) (hn : determinant k base σ z ≠ 0) :
    (determinant k base σ z)⁻¹ = 2*Complex.I*k.q / wronskian k base σ z x := by
  rw [wronskian_identity]
  field_simp [hn,k.nonzero,Complex.I_ne_zero]

end M15.Jost522.Fredholm.ComplexWave
