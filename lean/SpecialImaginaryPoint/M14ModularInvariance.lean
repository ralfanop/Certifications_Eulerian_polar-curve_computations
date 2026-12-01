import Mathlib

/-! M14.125 (35): the classical lattice-sum expression for j.
The algebraic reindexing is independent of a proof of convergence and
of nonvanishing of the discriminant on the upper half-plane. Those
analytic bridges remain separate. -/
noncomputable section
namespace Manuscript14.ModularInvariance

def lattice (z : ℂ) (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ)*z

def rot : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2,p.1)
  invFun p := (p.2,-p.1)
  left_inv p := by simp
  right_inv p := by simp

def eis (k : ℕ) (z : ℂ) : ℂ := ∑' p : ℤ × ℤ, (lattice z p ^ k)⁻¹

def g2 (z : ℂ) := 60 * eis 4 z
def g3 (z : ℂ) := 140 * eis 6 z

def latticeJ (z : ℂ) : ℂ :=
  1728 * g2 z ^ 3 / (g2 z ^ 3 - 27 * g3 z ^ 2)

theorem lattice_inversion (z : ℂ) (hz : z ≠ 0) (p : ℤ × ℤ) :
    lattice (-1/z) p = z⁻¹ * lattice z (rot p) := by
  simp [lattice,rot]
  field_simp [hz] <;> ring

theorem eisenstein_inversion (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    eis k (-1/z) = z^k * eis k z := by
  unfold eis
  rw [← tsum_mul_left]
  calc
    (∑' p : ℤ × ℤ, (lattice (-1/z) p ^ k)⁻¹) =
      ∑' p : ℤ × ℤ, z^k * (lattice z (rot p)^k)⁻¹ := by
        apply tsum_congr
        intro p
        rw [lattice_inversion z hz, mul_pow, inv_pow, mul_inv_rev, inv_inv]
        ring
    _ = ∑' p : ℤ × ℤ, z^k * (lattice z p^k)⁻¹ :=
      rot.tsum_eq (fun p : ℤ × ℤ => z^k * (lattice z p^k)⁻¹)

theorem j_inversion (z : ℂ) (hz : z ≠ 0) :
    latticeJ (-1/z) = latticeJ z := by
  unfold latticeJ g2 g3
  rw [eisenstein_inversion 4 z hz, eisenstein_inversion 6 z hz]
  have h : z^12 ≠ 0 := pow_ne_zero _ hz
  by_cases hd : (60 * eis 4 z)^3 - 27 * (140 * eis 6 z)^2 = 0
  · have hscaled : (60 * (z^4 * eis 4 z))^3 -
        27 * (140 * (z^6 * eis 6 z))^2 =
        z^12 * ((60 * eis 4 z)^3 - 27 * (140 * eis 6 z)^2) := by ring
    rw [hscaled,hd,mul_zero,div_zero,div_zero]
  · have hscaled : (60 * (z^4 * eis 4 z))^3 -
        27 * (140 * (z^6 * eis 6 z))^2 =
        z^12 * ((60 * eis 4 z)^3 - 27 * (140 * eis 6 z)^2) := by ring
    rw [hscaled]
    field_simp [h,hd] <;> ring

theorem companion_j :
    latticeJ (Complex.I * (Real.sqrt 2 : ℂ)) =
      latticeJ (Complex.I / (Real.sqrt 2 : ℂ)) := by
  have hr : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hr
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have h : -(1:ℂ)/(Complex.I/(Real.sqrt 2 : ℂ)) =
      Complex.I*(Real.sqrt 2 : ℂ) := by
    field_simp [hi,hs]
    rw [pow_two, Complex.I_mul_I]
  rw [← h]
  exact j_inversion _ (div_ne_zero hi hs)

#print axioms Manuscript14.ModularInvariance.lattice_inversion
#print axioms Manuscript14.ModularInvariance.eisenstein_inversion
#print axioms Manuscript14.ModularInvariance.j_inversion
#print axioms Manuscript14.ModularInvariance.companion_j

open EisensteinSeries ModularForm UpperHalfPlane
open scoped MatrixGroups

/-- Genuine absolute convergence of the full lattice Eisenstein series,
transported from the pinned Mathlib theorem by the coordinate swap. -/
theorem lattice_summable (k : ℕ) (hk : 3 ≤ k) (z : ℍ) :
    Summable (fun p : ℤ × ℤ => (lattice (z:ℂ) p ^ k)⁻¹) := by
  have h := (summable_prod_eisSummand hk z)
  have hs := (Equiv.prodComm ℤ ℤ).summable_iff.mpr h
  apply hs.congr
  intro p
  simp [Function.comp_def,eisSummand,lattice,zpow_neg,zpow_natCast,add_comm]

theorem lattice_eq_normalized (k : ℕ) (hk : 3 ≤ k) (z : ℍ) :
    eis k z = 2 * riemannZeta k * E hk z := by
  let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    (Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm
  have he : eis k z = ∑' v : Fin 2 → ℤ, eisSummand k v z := by
    unfold eis
    rw [← e.tsum_eq (fun v => eisSummand k v z)]
    apply tsum_congr
    intro p
    simp [e,eisSummand,lattice,zpow_neg,zpow_natCast,add_comm]
  rw [he,tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
  have hE : E hk z = (1/2:ℂ) * eisensteinSeries (N:=1) 0 k z := rfl
  rw [hE]
  ring

theorem zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6/945 := by
  have h := riemannZeta_two_mul_nat (k:=3) (by decide)
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h6 : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ,h5,Nat.choose]
  norm_num [bernoulli,h6] at h ⊢
  linear_combination h

theorem actual_g2 (z : ℍ) :
    g2 z = (4/3:ℂ)*(Real.pi:ℂ)^4*E₄ z := by
  unfold g2
  rw [lattice_eq_normalized 4 (by decide) z]
  norm_num [riemannZeta_four]
  <;> ring

theorem actual_g3 (z : ℍ) :
    g3 z = (8/27:ℂ)*(Real.pi:ℂ)^6*E₆ z := by
  unfold g3
  rw [lattice_eq_normalized 6 (by decide) z]
  norm_num only [Nat.cast_ofNat]
  rw [zeta_six]
  ring

theorem actual_discriminant (z : ℍ) :
    g2 z^3-27*g3 z^2 =
      4096*(Real.pi:ℂ)^12*ModularForm.discriminant z := by
  rw [actual_g2,actual_g3,ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem actual_discriminant_ne_zero (z : ℍ) :
    g2 z^3-27*g3 z^2 ≠ 0 := by
  rw [actual_discriminant]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp))
    (discriminant_ne_zero z)

/-- The literal lattice definition agrees with the classical analytic
normalized modular quotient, with the denominator nonzero everywhere
on the upper half-plane. -/
theorem latticeJ_eq_analytic (z : ℍ) :
    latticeJ z = E₄ z^3 / ModularForm.discriminant z := by
  unfold latticeJ
  rw [actual_discriminant,actual_g2]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := discriminant_ne_zero z
  field_simp [hp,hd] <;> ring

theorem analytic_j_inversion (z : ℍ) :
    E₄ (ModularGroup.S • z)^3 / ModularForm.discriminant (ModularGroup.S • z) =
      E₄ z^3 / ModularForm.discriminant z := by
  rw [← latticeJ_eq_analytic,← latticeJ_eq_analytic,UpperHalfPlane.modular_S_smul]
  convert j_inversion (z:ℂ) z.ne_zero using 1 <;> ring

#print axioms Manuscript14.ModularInvariance.lattice_summable
#print axioms Manuscript14.ModularInvariance.lattice_eq_normalized
#print axioms Manuscript14.ModularInvariance.zeta_six
#print axioms Manuscript14.ModularInvariance.actual_g2
#print axioms Manuscript14.ModularInvariance.actual_g3
#print axioms Manuscript14.ModularInvariance.actual_discriminant
#print axioms Manuscript14.ModularInvariance.actual_discriminant_ne_zero
#print axioms Manuscript14.ModularInvariance.latticeJ_eq_analytic
#print axioms Manuscript14.ModularInvariance.analytic_j_inversion
end Manuscript14.ModularInvariance
