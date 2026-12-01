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
end Manuscript14.ModularInvariance
