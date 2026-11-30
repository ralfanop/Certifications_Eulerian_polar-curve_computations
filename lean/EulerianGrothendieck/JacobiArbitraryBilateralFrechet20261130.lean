import EulerianGrothendieck.JacobiSchwartzFrechetTransport20261129
import EulerianGrothendieck.JacobiPropagation20261127

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory NormedSpace Set
open scoped SchwartzMap ENNReal Topology InnerProductSpace
namespace M12ArbitraryBilateralFrechet
open M12BilateralJacobi M12JacobiFourier M12SchwartzFrechetTransport
open M12JacobiCFCIntegral M12JacobiFrechet

set_option allowUnsafeReducibility true in
attribute [local reducible] M12JacobiFourier.skewSpace

local instance : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let x : H := lp.single 2 (0:ℤ) 1
  have he := congrArg (fun T : Op => T x (0:ℤ)) h
  change (0:ℂ) = x 0 at he
  simp [x,lp.single_apply] at he

/-- An arbitrary admissible bilateral pair; there is no support or
summability restriction on its difference. -/
def interpolate (u v : Bonds) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Bonds :=
  ⟨fun k => (1-t)*u.1 k + t*v.1 k, fun k => by
    have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    refine ⟨add_nonneg (mul_nonneg h₀ (u.2 k).1)
      (mul_nonneg ht.1 (v.2 k).1), ?_⟩
    calc
      _ ≤ (1-t)*(1/2:ℝ)+t*(1/2:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (u.2 k).2 h₀)
          (mul_le_mul_of_nonneg_left (v.2 k).2 ht.1)
      _ = _ := by ring⟩

def direction (u v : Bonds) : ℝ →L[ℝ] skewSpace Op :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (actualGenerator v-actualGenerator u)

theorem direction_apply (u v : Bonds) (t : ℝ) :
    direction u v t = t • (actualGenerator v-actualGenerator u) := rfl

def pathGenerator (u v : Bonds) (t : ℝ) : skewSpace Op :=
  actualGenerator u + direction u v t

theorem generator_interpolation (u v : Bonds) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    actualGenerator (interpolate u v t ht) = pathGenerator u v t := by
  unfold pathGenerator
  rw [direction_apply]
  apply Subtype.ext
  change Complex.I • J (interpolate u v t ht) =
    Complex.I • J u + t • (Complex.I • J v - Complex.I • J u)
  ext x k
  change Complex.I * J (interpolate u v t ht) x k =
    Complex.I * J u x k + (t:ℂ)*(Complex.I * J v x k-Complex.I * J u x k)
  simp only [J_apply, interpolate]
  push_cast
  ring

/-- Actual operator-norm Frechet derivative along a full bilateral
direction, without any finite-support restriction. -/
theorem actual_bilateral_path_hasFDerivAt (u v : Bonds) (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    HasFDerivAt
      (fun s : ℝ => fourierOp (actualWeight g) (pathGenerator u v s))
      ((∫ a, integrandD (actualWeight g) (pathGenerator u v t) a).comp
        (direction u v)) t := by
  have hL : HasFDerivAt (direction u v) (direction u v) t :=
    (direction u v).hasFDerivAt
  have hP : HasFDerivAt (pathGenerator u v) (direction u v) t := by
    have h := (hasFDerivAt_const (actualGenerator u) t).add hL
    simpa only [pathGenerator,Pi.add_apply,zero_add] using h
  exact (actual_fourier_hasFDerivAt g (pathGenerator u v t)).comp t hP

/-- The extension along that full direction is exactly the actual CFC
on every admissible point of the chord. -/
theorem actual_cfc_along_chord (u v : Bonds) (g : 𝓢(ℝ,ℂ)) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    hom (interpolate u v t ht)
      (⟨fun z : Spec (interpolate u v t ht) => g (z:ℂ).re,
        g.continuous.comp (Complex.continuous_re.comp continuous_subtype_val)⟩ :
          C(Spec (interpolate u v t ht),ℂ)) =
        fourierOp (actualWeight g) (pathGenerator u v t) := by
  rw [actual_cfc_transport, generator_interpolation u v t ht]

/-- A full bilateral difference annihilates the row whenever the two
incident bonds agree, irrespective of the remaining infinite tail. -/
theorem difference_row_zero (v w : Bonds) (x : H) (k : ℤ)
    (h₀ : v.1 k = w.1 k) (h₁ : v.1 (k+1) = w.1 (k+1)) :
    (J v-J w) x k = 0 := by
  change J v x k-J w x k = 0
  rw [J_apply,J_apply,h₀,h₁,sub_self]

/-- Exact locality of every differentiated power for an arbitrary
infinite bilateral perturbation vanishing in the indicated window. -/
theorem powerD_infinite_difference_local (u v w : Bonds) (n : ℕ) (k l : ℤ)
    (h : ∀ m : ℤ, k-(n:ℤ) ≤ m → m ≤ k+(n:ℤ) → v.1 m = w.1 m) :
    entry (powerD (J u) n (J v-J w)) k l = 0 := by
  induction n generalizing k with
  | zero => simp [powerD,entry]
  | succ n ih =>
      have hm : entry (powerD (J u) n (J v-J w)) (k-1) l = 0 :=
        ih (k-1) (fun m hlo hhi => h m (by omega) (by omega))
      have hp : entry (powerD (J u) n (J v-J w)) (k+1) l = 0 :=
        ih (k+1) (fun m hlo hhi => h m (by omega) (by omega))
      have h₀ : v.1 k = w.1 k := h k (by omega) (by omega)
      have h₁ : v.1 (k+1) = w.1 (k+1) := h (k+1) (by omega) (by omega)
      unfold entry at hm hp ⊢
      rw [powerD_succ]
      change J u ((powerD (J u) n (J v-J w)) (lp.single 2 l 1)) k +
        (J v-J w) (((J u)^n) (lp.single 2 l 1)) k = 0
      rw [J_apply,hm,hp,difference_row_zero v w _ k h₀ h₁]
      ring

end M12ArbitraryBilateralFrechet
#print axioms M12ArbitraryBilateralFrechet.direction_apply
#print axioms M12ArbitraryBilateralFrechet.generator_interpolation
#print axioms M12ArbitraryBilateralFrechet.actual_bilateral_path_hasFDerivAt
#print axioms M12ArbitraryBilateralFrechet.actual_cfc_along_chord
#print axioms M12ArbitraryBilateralFrechet.difference_row_zero
#print axioms M12ArbitraryBilateralFrechet.powerD_infinite_difference_local
