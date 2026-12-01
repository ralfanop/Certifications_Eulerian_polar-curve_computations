import Mathlib

/-! Closed domination of complex L² by real L² and transport through
Euler approximations.  This is the strong-limit step of the magnetic
semigroup comparison; it does not assume or assert a PDE realization
of the resolvent inequality. -/
noncomputable section
open MeasureTheory Filter Topology
namespace M14.MagneticComparison

private theorem norm_lipschitz_one {E : Type*} [NormedAddCommGroup E] :
    LipschitzWith 1 (norm : E → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def modulus (u : Lp ℂ 2 μ) : Lp ℝ 2 μ :=
  (norm_lipschitz_one : LipschitzWith 1 (norm : ℂ → ℝ)).compLp norm_zero u

theorem modulus_ae (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, modulus μ u x = ‖u x‖ :=
  (norm_lipschitz_one : LipschitzWith 1 (norm : ℂ → ℝ)).coeFn_compLp norm_zero u

theorem modulus_cont : Continuous (modulus μ) :=
  (norm_lipschitz_one : LipschitzWith 1 (norm : ℂ → ℝ)).continuous_compLp norm_zero

def dominates (u : Lp ℂ 2 μ) (v : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ‖u x‖ ≤ v x

def leAE (v w : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, v x ≤ w x

theorem dominates_iff (u : Lp ℂ 2 μ) (v : Lp ℝ 2 μ) :
    dominates μ u v ↔ leAE μ (modulus μ u) v := by
  constructor <;> intro h
  · filter_upwards [h, modulus_ae μ u] with x hx he
    simpa [he] using hx
  · filter_upwards [h, modulus_ae μ u] with x hx he
    simpa [he] using hx

def realMod (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (norm_lipschitz_one : LipschitzWith 1 (norm : ℝ → ℝ)).compLp norm_zero v

theorem realMod_ae (v : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, realMod μ v x = |v x| := by
  filter_upwards [(norm_lipschitz_one : LipschitzWith 1 (norm : ℝ → ℝ)).coeFn_compLp norm_zero v] with x hx
  simpa [realMod, Real.norm_eq_abs, Function.comp_def] using hx

theorem realMod_cont : Continuous (realMod μ) :=
  (norm_lipschitz_one : LipschitzWith 1 (norm : ℝ → ℝ)).continuous_compLp norm_zero

theorem realMod_eq_iff (v : Lp ℝ 2 μ) :
    realMod μ v = v ↔ ∀ᵐ x ∂μ, 0 ≤ v x := by
  constructor
  · intro h
    filter_upwards [realMod_ae μ v] with x hx
    rw [h] at hx
    exact abs_nonneg (v x) |>.trans_eq hx.symm
  · intro h
    apply Lp.ext
    filter_upwards [h, realMod_ae μ v] with x hx he
    rw [he, abs_of_nonneg hx]

theorem dominates_closed :
    IsClosed {p : Lp ℂ 2 μ × Lp ℝ 2 μ | dominates μ p.1 p.2} := by
  let d : Lp ℂ 2 μ × Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun p => p.2 - modulus μ p.1
  have hd : Continuous d := continuous_snd.sub ((modulus_cont μ).comp continuous_fst)
  have he : {p : Lp ℂ 2 μ × Lp ℝ 2 μ | dominates μ p.1 p.2} =
      {p | realMod μ (d p) = d p} := by
    ext p
    change dominates μ p.1 p.2 ↔ realMod μ (d p) = d p
    rw [realMod_eq_iff, dominates_iff]
    constructor
    · intro h
      filter_upwards [h, Lp.coeFn_sub p.2 (modulus μ p.1)] with x hx hsub
      change 0 ≤ (p.2 - modulus μ p.1) x
      rw [hsub]
      exact sub_nonneg.mpr hx
    · intro h
      filter_upwards [h, Lp.coeFn_sub p.2 (modulus μ p.1)] with x hx hsub
      change 0 ≤ (p.2 - modulus μ p.1) x at hx
      rw [hsub] at hx
      exact sub_nonneg.mp hx
  rw [he]
  exact isClosed_eq ((realMod_cont μ).comp hd) hd

theorem iterates_dominate
    (R : Lp ℂ 2 μ → Lp ℂ 2 μ) (S : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hR : ∀ u, dominates μ (R u) (S (modulus μ u)))
    (hS : ∀ v w, leAE μ v w → leAE μ (S v) (S w))
    (u : Lp ℂ 2 μ) (n : ℕ) :
    dominates μ ((R^[n]) u) ((S^[n]) (modulus μ u)) := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, dominates_iff] using
      (show leAE μ (modulus μ u) (modulus μ u) from Filter.Eventually.of_forall (fun _ => le_rfl))
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have h := hS _ _ ((dominates_iff μ _ _).mp ih)
    filter_upwards [hR ((R^[n]) u), h] with x hx hy
    exact hx.trans hy

theorem strong_limit_domination
    (u : ℕ → Lp ℂ 2 μ) (v : ℕ → Lp ℝ 2 μ)
    (U : Lp ℂ 2 μ) (V : Lp ℝ 2 μ)
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (h : ∀ n, dominates μ (u n) (v n)) :
    dominates μ U V :=
  (dominates_closed μ).mem_of_tendsto (hu.prodMk_nhds hv)
    (Filter.Eventually.of_forall h)

theorem euler_semigroup_domination
    (R : ℕ → Lp ℂ 2 μ → Lp ℂ 2 μ)
    (S : ℕ → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hR : ∀ n u, dominates μ (R n u) (S n (modulus μ u)))
    (hS : ∀ n v w, leAE μ v w → leAE μ (S n v) (S n w))
    (u U : Lp ℂ 2 μ) (V : Lp ℝ 2 μ)
    (hu : Tendsto (fun n => ((R n)^[n]) u) atTop (𝓝 U))
    (hv : Tendsto (fun n => ((S n)^[n]) (modulus μ u)) atTop (𝓝 V)) :
    dominates μ U V :=
  strong_limit_domination μ _ _ _ _ hu hv
    (fun n => iterates_dominate μ (R n) (S n) (hR n) (hS n) u n)

theorem kernel_square_comparison
    (K : X → ℂ) (G : X → ℝ)
    (hK : Integrable (fun x => ‖K x‖ ^ 2) μ)
    (hG : Integrable (fun x => G x ^ 2) μ)
    (h : ∀ᵐ x ∂μ, ‖K x‖ ≤ G x) :
    (∫ x, ‖K x‖ ^ 2 ∂μ) ≤ ∫ x, G x ^ 2 ∂μ := by
  apply integral_mono_ae hK hG
  filter_upwards [h] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

end M14.MagneticComparison

#print axioms M14.MagneticComparison.modulus_ae
#print axioms M14.MagneticComparison.modulus_cont
#print axioms M14.MagneticComparison.dominates_iff
#print axioms M14.MagneticComparison.realMod_ae
#print axioms M14.MagneticComparison.realMod_cont
#print axioms M14.MagneticComparison.realMod_eq_iff
#print axioms M14.MagneticComparison.dominates_closed
#print axioms M14.MagneticComparison.iterates_dominate
#print axioms M14.MagneticComparison.strong_limit_domination
#print axioms M14.MagneticComparison.euler_semigroup_domination
#print axioms M14.MagneticComparison.kernel_square_comparison
