import Manuscript15.EllipticRay
import Manuscript15.ConcreteCreaseRemainder20261127
/- M15 PHYSICS v3, 448 pp. SHA-256 of 15.tex
ca4748c86d82851fc2b032d4da920acffc68d3c133584c277bd497e30ba1305d
Prop. 19.4 (1797–1799), pp. 416–417. The geodesic primitive is evaluated at sinh u.
The box estimate from the existing integrated phase is transferred to positive integer orders.
-/
open MeasureTheory Filter Set Topology Real
noncomputable section
namespace OrbitCrease
open EllipticRay

def bOf (k : ℝ) := k / √(1+k^2)
def cOf (k : ℝ) := 1 / √(1+k^2)
def D (k u : ℝ) := cosh u * cos (orbit (bOf k) (cOf k) (sinh u)) - 1

theorem c_pos (k : ℝ) : 0 < cOf k := by unfold cOf; positivity

theorem complement (k : ℝ) : cOf k ^ 2 = 1 - bOf k ^ 2 := by
  unfold cOf bOf
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem ratio (k : ℝ) : bOf k / cOf k = k := by
  unfold cOf bOf
  field_simp

theorem hyperbolic_deriv (k t : ℝ) :
    HasDerivAt (fun u => orbit (bOf k) (cOf k) (sinh u))
      (bOf k / √(cosh t ^ 2 - bOf k ^ 2)) t := by
  have ht := (orbit_deriv (bOf k) (c_pos k) (sinh t)).comp t (Real.hasDerivAt_sinh t)
  have he : 1 + sinh t ^ 2 = cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  have hg : cOf k ^ 2 + sinh t ^ 2 = cosh t ^ 2 - bOf k ^ 2 := by rw [complement]; linarith
  have hp := Real.cosh_pos t
  have eq : bOf k * Q (cOf k) (sinh t) * cosh t = bOf k / √(cosh t ^ 2 - bOf k ^ 2) := by
    unfold Q
    rw [he,hg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,
      ← mul_div_assoc, mul_one, div_mul_eq_mul_div, mul_comm (bOf k), mul_div_mul_left _ _ hp.ne']
  rw [eq] at ht
  exact ht

theorem orbit_sinh (k u : ℝ) :
    orbit (bOf k) (cOf k) (sinh u) = ∫ t in (0:ℝ)..u, bOf k / √(cosh t ^ 2 - bOf k ^ 2) := by
  have hf : Continuous (fun t => bOf k / √(cosh t ^ 2 - bOf k ^ 2)) := by
    apply continuous_const.div
    · fun_prop
    · intro t
      apply (Real.sqrt_pos.2 _).ne'
      nlinarith [Real.cosh_sq_sub_sinh_sq t, complement k, sq_pos_of_pos (c_pos k), sq_nonneg (sinh t)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hyperbolic_deriv k t)
    (hf.intervalIntegrable 0 u)]
  simp [orbit_zero]

def eps (m : ℕ) : ℝ := 1 / (m:ℝ) ^ (1/4:ℝ)

theorem eps_pos {m : ℕ} (hm : 0 < m) : 0 < eps m := by unfold eps; positivity

theorem eps_limit : Tendsto eps atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold eps
  simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), one_div] using h

theorem radicand_eventually (L : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℝ, |l| ≤ L → 0 < 1-80*l*eps m ^ 2 := by
  have he : Tendsto (fun m => 80*L*eps m ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 80*L)).mul (eps_limit.pow 2)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm
  intro l hl
  nlinarith [mul_le_mul_of_nonneg_right (le_trans (le_abs_self l) hl) (sq_nonneg (eps m))]

open Manuscript15.ConcreteCreaseRemainder20261127

theorem D_eq (k u : ℝ) : D k u = crease k u := by
  unfold D crease
  rw [orbit_sinh]
  exact congrArg (fun y => cosh u * cos y - 1) (phase_original_kernel k u).symm

theorem actual_sixth (k u : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 3/2) (hu : |u| ≤ 1/8) :
    |D k u - ((1-k^2)/2 * u^2 + (1-2*k^2+5*k^4)/24 * u^4)| ≤ (81920/3:ℝ)*|u|^6 := by
  rw [D_eq]
  exact concrete_crease_sixth_remainder k u hk hk' hu

theorem actual_self_dual (u : ℝ) (hu : |u| ≤ 1/8) :
    |D 1 u - u^4/6| ≤ (81920/3:ℝ)*|u|^6 := by
  rw [D_eq]
  exact concrete_self_dual_remainder u hu

theorem tuned_uniform (V L : ℝ) (hV : 0 ≤ V) (hL : 0 ≤ L) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ l v : ℝ, |v| ≤ V → |l| ≤ L →
    0 < 1-80*l*eps m ^ 2 ∧
    |3*D (√(1-80*l*eps m ^ 2)) (eps m*v)/(20*eps m ^ 4)-(v^4/40+6*l*v^2)| < η := by
  obtain ⟨δ,hδ,hh⟩ := concrete_scaled_locally_uniform V L hV hL η hη
  filter_upwards [eventually_gt_atTop (0:ℕ), eps_limit.eventually (gt_mem_nhds hδ),
    radicand_eventually L] with m hm he hr
  intro l v hv hl
  refine ⟨hr l hl, ?_⟩
  rw [D_eq]
  exact hh (eps m) l v (eps_pos hm) he hv hl

end OrbitCrease

#print axioms OrbitCrease.c_pos
#print axioms OrbitCrease.complement
#print axioms OrbitCrease.ratio
#print axioms OrbitCrease.hyperbolic_deriv
#print axioms OrbitCrease.orbit_sinh
#print axioms OrbitCrease.eps_pos
#print axioms OrbitCrease.eps_limit
#print axioms OrbitCrease.radicand_eventually
#print axioms OrbitCrease.D_eq
#print axioms OrbitCrease.actual_sixth
#print axioms OrbitCrease.actual_self_dual
#print axioms OrbitCrease.tuned_uniform
