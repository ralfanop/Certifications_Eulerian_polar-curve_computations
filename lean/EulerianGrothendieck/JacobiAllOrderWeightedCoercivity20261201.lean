import EulerianGrothendieck.JacobiSmoothBondTaylorTransfer20261201
import Mathlib

set_option maxHeartbeats 6000000

noncomputable section
open Finset Set
namespace M12AllOrderWeightedCoercivity
open M12SmoothBondTaylorTransfer

theorem quad_split (W : Finset ℤ) (B : ℤ → ℤ → ℝ) (s d : ℤ → ℝ)
    (hsym : ∀ k ∈ W, ∀ m ∈ W, B k m = B m k) :
    ∑ k ∈ W, s k ^ 2 * d k * ∑ m ∈ W, B k m * d m =
      ∑ k ∈ W, ∑ m ∈ W, B k m * (s k * d k) * (s m * d m) +
        (1/2) * ∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m := by
  have hT2 : ∑ k ∈ W, ∑ m ∈ W, s m ^ 2 * B k m * d k * d m =
      ∑ k ∈ W, ∑ m ∈ W, s k ^ 2 * B k m * d k * d m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
    rw [hsym m hm k hk]; ring
  have hL : ∑ k ∈ W, s k ^ 2 * d k * ∑ m ∈ W, B k m * d m =
      ∑ k ∈ W, ∑ m ∈ W, s k ^ 2 * B k m * d k * d m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hR : ∑ k ∈ W, ∑ m ∈ W, B k m * (s k * d k) * (s m * d m) +
        (1/2) * ∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m =
      (1/2) * ∑ k ∈ W, ∑ m ∈ W, s k ^ 2 * B k m * d k * d m +
        (1/2) * ∑ k ∈ W, ∑ m ∈ W, s m ^ 2 * B k m * d k * d m := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hL, hR, hT2]
  ring

theorem correction_lower (W : Finset ℤ) (B : ℤ → ℤ → ℝ) (s d : ℤ → ℝ) (E S : ℝ) (K : ℤ → ℤ → ℝ)
    (hE : 0 ≤ E) (hK : ∀ k m, 0 ≤ K k m)
    (hKs : ∀ k m, K k m = K m k)
    (hsym : ∀ k ∈ W, ∀ m ∈ W, B k m = B m k)
    (hss : ∀ k m : ℤ, (s k - s m) ^ 2 ≤ E * K k m * (s k * s m))
    (hrow : ∀ k ∈ W, ∑ m ∈ W, K k m * |B k m| ≤ S) :
    -(E * S / 2) * ∑ k ∈ W, s k ^ 2 * d k ^ 2 ≤
      (1/2) * ∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m := by
  set P : ℤ → ℤ → ℝ := fun k m => K k m * |B k m|
  have hterm : ∀ k m : ℤ, |(s k - s m) ^ 2 * B k m * d k * d m| ≤
      E / 2 * P k m * (s k ^ 2 * d k ^ 2 + s m ^ 2 * d m ^ 2) := by
    intro k m
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 := hss k m
    have h2 : s k * s m * (|d k| * |d m|) ≤ (s k ^ 2 * d k ^ 2 + s m ^ 2 * d m ^ 2) / 2 := by
      nlinarith [sq_nonneg (s k * |d k| - s m * |d m|), sq_abs (d k), sq_abs (d m)]
    have hB := abs_nonneg (B k m)
    have hdd : 0 ≤ |d k| * |d m| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hEK : 0 ≤ E * K k m * |B k m| :=
      mul_nonneg (mul_nonneg hE (hK k m)) hB
    calc (s k - s m) ^ 2 * |B k m| * |d k| * |d m|
        = (s k - s m) ^ 2 * (|B k m| * (|d k| * |d m|)) := by ring
      _ ≤ E * K k m * (s k * s m) * (|B k m| * (|d k| * |d m|)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hB hdd)
      _ = E * K k m * |B k m| * (s k * s m * (|d k| * |d m|)) := by ring
      _ ≤ E * K k m * |B k m| *
            ((s k ^ 2 * d k ^ 2 + s m ^ 2 * d m ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 hEK
      _ = E / 2 * P k m * (s k ^ 2 * d k ^ 2 + s m ^ 2 * d m ^ 2) := by
          simp only [P]; ring
  have hPsym : ∀ k ∈ W, ∀ m ∈ W, P k m = P m k := by
    intro k hk m hm; simp only [P]; rw [hsym k hk m hm,hKs k m]
  have hswap : ∑ k ∈ W, ∑ m ∈ W, P k m * (s m ^ 2 * d m ^ 2) =
      ∑ k ∈ W, ∑ m ∈ W, P k m * (s k ^ 2 * d k ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
    rw [hPsym m hm k hk]
  have hrow' : ∑ k ∈ W, ∑ m ∈ W, P k m * (s k ^ 2 * d k ^ 2) ≤
      S * ∑ k ∈ W, s k ^ 2 * d k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow k hk) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have habs : |∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m| ≤
      E * S * ∑ k ∈ W, s k ^ 2 * d k ^ 2 := by
    calc |∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m|
        ≤ ∑ k ∈ W, |∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ W, ∑ m ∈ W, |(s k - s m) ^ 2 * B k m * d k * d m| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ W, ∑ m ∈ W, E / 2 * P k m * (s k ^ 2 * d k ^ 2 + s m ^ 2 * d m ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => hterm k m
      _ = E / 2 * (∑ k ∈ W, ∑ m ∈ W, P k m * (s k ^ 2 * d k ^ 2) +
            ∑ k ∈ W, ∑ m ∈ W, P k m * (s m ^ 2 * d m ^ 2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = E * ∑ k ∈ W, ∑ m ∈ W, P k m * (s k ^ 2 * d k ^ 2) := by rw [hswap]; ring
      _ ≤ E * (S * ∑ k ∈ W, s k ^ 2 * d k ^ 2) :=
          mul_le_mul_of_nonneg_left hrow' hE
      _ = E * S * ∑ k ∈ W, s k ^ 2 * d k ^ 2 := by ring
  have := neg_abs_le (∑ k ∈ W, ∑ m ∈ W, (s k - s m) ^ 2 * B k m * d k * d m)
  linarith

theorem energy_of_coercive (W : Finset ℤ) (w d h : ℤ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ k ∈ W, 0 ≤ w k)
    (hc : μ / 2 * ∑ k ∈ W, w k * d k ^ 2 ≤ ∑ k ∈ W, w k * d k * h k) :
    ∑ k ∈ W, w k * d k ^ 2 ≤ 4 / μ ^ 2 * ∑ k ∈ W, w k * h k ^ 2 := by
  set X := ∑ k ∈ W, w k * d k ^ 2
  set P := ∑ k ∈ W, w k * d k * h k
  set Y := ∑ k ∈ W, w k * h k ^ 2
  have hs : 0 ≤ ∑ k ∈ W, w k * (μ / 2 * d k - h k) ^ 2 :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)
  have he : ∑ k ∈ W, w k * (μ / 2 * d k - h k) ^ 2 = (μ / 2) ^ 2 * X - 2 * (μ / 2) * P + Y := by
    simp only [X, P, Y, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he] at hs
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ2]
  nlinarith

theorem summable_profile {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun n : ℤ => ((1 + ε * |(n:ℝ)|) ^ p)⁻¹) := by
  have hb : (1:ℝ) < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow hb).mul_left ((ε ^ p)⁻¹)) ?_
  filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton (0:ℤ))] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from hn)
  have ha : 0 < |(n:ℝ)| := abs_pos.mpr hn0
  have hpos : 0 < 1 + ε * |(n:ℝ)| := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le _)), Real.rpow_neg ha.le,
    Real.rpow_natCast, ← mul_inv, ← mul_pow]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith

theorem sum_le_tsum_of_injOn {A : Finset ℤ} (φ : ℤ → ℤ) {g : ℤ → ℝ}
    (hinj : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y) (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) :
    ∑ k ∈ A, g (φ k) ≤ ∑' n, g n := by
  rw [← Finset.sum_image hinj]
  exact hg.sum_le_tsum _ (fun n _ => hg0 n)

/-! ## The decay kernel has uniformly bounded second row moments -/


/-- Weighted symmetrisation at arbitrary order, for any nonnegative symmetric
moment kernel. The positive quadratic form is used, not assumed coercivity. -/
theorem weighted_coercivity_general (W : Finset ℤ) (s d r μ : ℤ → ℝ)
    (B K : ℤ → ℤ → ℝ) (E S μ₀ : ℝ)
    (hE : 0 ≤ E) (hK : ∀ k m, 0 ≤ K k m) (hKs : ∀ k m, K k m = K m k)
    (hsym : ∀ k ∈ W, ∀ m ∈ W, B k m = B m k)
    (hpsd : ∀ x : ℤ → ℝ, 0 ≤ ∑ k ∈ W, ∑ m ∈ W, B k m*x k*x m)
    (hss : ∀ k m : ℤ, (s k-s m)^2 ≤ E*K k m*(s k*s m))
    (hrow : ∀ k ∈ W, ∑ m ∈ W, K k m*|B k m| ≤ S)
    (hμ : ∀ k ∈ W, μ₀ ≤ μ k)
    (hr : ∀ k ∈ W, r k = ∑ m ∈ W, B k m*d m + μ k*d k)
    (hsmall : E*S ≤ μ₀) :
    μ₀/2 * ∑ k ∈ W, s k^2*d k^2 ≤ ∑ k ∈ W, s k^2*d k*r k := by
  have hsplit := quad_split W B s d hsym
  have hcorr := correction_lower W B s d E S K hE hK hKs hsym hss hrow
  have hpos := hpsd (fun k => s k*d k)
  have hexp : ∑ k ∈ W, s k^2*d k*r k =
      (∑ k ∈ W, s k^2*d k*∑ m ∈ W, B k m*d m) +
        ∑ k ∈ W, μ k*(s k^2*d k^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hr k hk]
    ring
  have hdiag : μ₀*∑ k ∈ W, s k^2*d k^2 ≤ ∑ k ∈ W, μ k*(s k^2*d k^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (hμ k hk) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hX : 0 ≤ ∑ k ∈ W, s k^2*d k^2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hexp,hsplit]
  nlinarith

def Z2 : ℝ := ∑' n : ℤ, ((1+1*|(n:ℝ)|)^2)⁻¹

def rootWeight (p : ℕ) (ε : ℝ) (j k : ℤ) : ℝ :=
  ((1+ε*|(k:ℝ)-j|)^p)⁻¹

def momentKernel (p : ℕ) (ε : ℝ) (k m : ℤ) : ℝ :=
  |(k:ℝ)-m|^2*(1+ε*|(k:ℝ)-m|)^(p-2)

theorem momentKernel_symm (p : ℕ) (ε : ℝ) (k m : ℤ) :
    momentKernel p ε k m = momentKernel p ε m k := by
  unfold momentKernel
  rw [abs_sub_comm (k:ℝ) (m:ℝ)]

theorem momentKernel_nonneg (p : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (k m : ℤ) :
    0 ≤ momentKernel p ε k m := by unfold momentKernel; positivity

theorem rootWeight_self (p : ℕ) (ε : ℝ) (j : ℤ) : rootWeight p ε j j=1 := by
  simp [rootWeight]

theorem inverse_power_ratio (p : ℕ) (x y Q : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hQ : Q=y/x) :
    ((x^p)⁻¹-(y^p)⁻¹)^2 =
      ((Q^p-1)^2/Q^p)*((x^p)⁻¹*(y^p)⁻¹) := by
  subst Q
  rw [div_pow]
  have hxp : x^p ≠ 0 := pow_ne_zero _ (ne_of_gt hx)
  have hyp : y^p ≠ 0 := pow_ne_zero _ (ne_of_gt hy)
  field_simp [hxp,hyp] <;> ring

theorem rootWeight_ratio_ordered (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 ≤ ε)
    (j k m : ℤ) (hord : |(k:ℝ)-j| ≤ |(m:ℝ)-j|) :
    (rootWeight p ε j k-rootWeight p ε j m)^2 ≤
      ((p:ℝ)^2*ε^2)*momentKernel p ε k m*
        (rootWeight p ε j k*rootWeight p ε j m) := by
  let x := 1+ε*|(k:ℝ)-j|
  let y := 1+ε*|(m:ℝ)-j|
  let a := |(k:ℝ)-m|
  let Q := y/x
  have hx : 1 ≤ x := by dsimp [x]; nlinarith [mul_nonneg hε (abs_nonneg ((k:ℝ)-j))]
  have hy : 1 ≤ y := by dsimp [y]; nlinarith [mul_nonneg hε (abs_nonneg ((m:ℝ)-j))]
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have ha : 0 ≤ a := abs_nonneg _
  have hxy : x ≤ y := by dsimp [x,y]; linarith [mul_le_mul_of_nonneg_left hord hε]
  have hQ : 1 ≤ Q := (le_div_iff₀ hxpos).2 (by simpa using hxy)
  have hdist : |(m:ℝ)-j|-|(k:ℝ)-j| ≤ a := by
    have h := abs_abs_sub_abs_le_abs_sub ((m:ℝ)-j) ((k:ℝ)-j)
    have h' : (m:ℝ)-j-((k:ℝ)-j) = -((k:ℝ)-m) := by ring
    rw [h',abs_neg] at h
    exact (le_abs_self _).trans h
  have hQ' : Q ≤ 1+ε*a := by
    apply (div_le_iff₀ hxpos).2
    have hyx : y-x ≤ ε*a := by
      dsimp [x,y]
      linarith [mul_le_mul_of_nonneg_left hdist hε]
    have ht : ε*a ≤ ε*a*x := by nlinarith [mul_nonneg (mul_nonneg hε ha) (sub_nonneg.mpr hx)]
    nlinarith
  have hsq : (Q-1)^2 ≤ (ε*a)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hQ) (by linarith) 2
  have hpw : Q^(p-2) ≤ (1+ε*a)^(p-2) :=
    pow_le_pow_left₀ (by linarith) hQ' _
  have h := power_ratio_bound Q hQ p hp
  have hbound : (Q^p-1)^2/Q^p ≤ ((p:ℝ)^2*ε^2)*momentKernel p ε k m := by
    refine h.trans ?_
    calc
      _ ≤ (p:ℝ)^2*((ε*a)^2*(1+ε*a)^(p-2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hsq hpw (by positivity) (by positivity)) (sq_nonneg _)
      _ = _ := by unfold momentKernel; dsimp [a]; ring
  change ((x^p)⁻¹-(y^p)⁻¹)^2 ≤ _*((x^p)⁻¹*(y^p)⁻¹)
  rw [inverse_power_ratio p x y Q hxpos hypos rfl]
  exact mul_le_mul_of_nonneg_right hbound (by positivity)

/-- Equation (201), with its stated exponent and no first-order restriction. -/
theorem rootWeight_ratio (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 ≤ ε) (j k m : ℤ) :
    (rootWeight p ε j k-rootWeight p ε j m)^2 ≤
      ((p:ℝ)^2*ε^2)*momentKernel p ε k m*
        (rootWeight p ε j k*rootWeight p ε j m) := by
  rcases le_total |(k:ℝ)-j| |(m:ℝ)-j| with h|h
  · exact rootWeight_ratio_ordered p hp ε hε j k m h
  · have he := rootWeight_ratio_ordered p hp ε hε j m k h
    rw [momentKernel_symm p ε m k,mul_comm (rootWeight p ε j m) (rootWeight p ε j k)] at he
    convert he using 1 <;> ring

/-- Uniform row control using the exponent P≥p+2 (in particular P=3N+2). -/
theorem moment_row_bound (W : Finset ℤ) (p P : ℕ) (hp : 2 ≤ p) (hP : p+2 ≤ P)
    (ε C : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (B : ℤ → ℤ → ℝ)
    (hdec : ∀ k m : ℤ, |B k m| ≤ C*((1+|(k:ℝ)-m|)^P)⁻¹) (k : ℤ) :
    ∑ m ∈ W, momentKernel p ε k m*|B k m| ≤ C*Z2 := by
  have hpt (m : ℤ) : momentKernel p ε k m*|B k m| ≤
      C*((1+1*|((k-m:ℤ):ℝ)|)^2)⁻¹ := by
    rw [Int.cast_sub,one_mul]
    let a := |(k:ℝ)-m|
    have ha : 0 ≤ a := abs_nonneg _
    have h1 : 1 ≤ 1+a := by linarith
    have h2 : 1+ε*a ≤ 1+a := by nlinarith [mul_nonneg (sub_nonneg.mpr hε1) ha]
    have hm : momentKernel p ε k m ≤ (1+a)^p := by
      unfold momentKernel
      change a^2*(1+ε*a)^(p-2) ≤ _
      calc
        _ ≤ (1+a)^2*(1+a)^(p-2) :=
          mul_le_mul (pow_le_pow_left₀ ha (by linarith) 2)
            (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add,show 2+(p-2)=p by omega]
    calc
      _ ≤ (1+a)^p*(C*((1+a)^P)⁻¹) :=
        mul_le_mul hm (hdec k m) (abs_nonneg _) (by positivity)
      _ ≤ (1+a)^p*(C*((1+a)^(p+2))⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hC
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hP)
      _ = _ := by
        rw [pow_add]
        change (1+a)^p*(C*((1+a)^p*(1+a)^2)⁻¹)=C*((1+a)^2)⁻¹
        field_simp [show 1+a ≠ 0 by linarith] <;> ring
  calc
    _ ≤ ∑ m ∈ W, C*((1+1*|((k-m:ℤ):ℝ)|)^2)⁻¹ := Finset.sum_le_sum fun m _ => hpt m
    _ = C*∑ m ∈ W, ((1+1*|((k-m:ℤ):ℝ)|)^2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ C*Z2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact sum_le_tsum_of_injOn (fun m => k-m) (fun x _ y _ h => by omega)
        (fun n => inv_nonneg.mpr (by positivity)) (summable_profile one_pos le_rfl)

/-- The actual manuscript weights produce coercivity at every N≥1. -/
theorem theorem516_weighted_coercivity (W : Finset ℤ) (j : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (ε C μ₀ : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (B : ℤ → ℤ → ℝ) (d r μ : ℤ → ℝ)
    (hsym : ∀ k ∈ W, ∀ m ∈ W, B k m=B m k)
    (hpsd : ∀ x : ℤ → ℝ, 0 ≤ ∑ k ∈ W, ∑ m ∈ W, B k m*x k*x m)
    (hdec : ∀ k m : ℤ, |B k m| ≤ C*((1+|(k:ℝ)-m|)^(3*N+2))⁻¹)
    (hμ : ∀ k ∈ W, μ₀ ≤ μ k)
    (hr : ∀ k ∈ W, r k=∑ m ∈ W, B k m*d m + μ k*d k)
    (hsmall : (((N+1:ℕ):ℝ)^2*ε^2)*(C*Z2) ≤ μ₀) :
    μ₀/2*∑ k ∈ W, (rootWeight (N+1) ε j k)^2*d k^2 ≤
      ∑ k ∈ W, (rootWeight (N+1) ε j k)^2*d k*r k := by
  apply weighted_coercivity_general W (rootWeight (N+1) ε j) d r μ B
    (momentKernel (N+1) ε) (((N+1:ℕ):ℝ)^2*ε^2) (C*Z2) μ₀
    (by positivity) (momentKernel_nonneg _ _ hε) (momentKernel_symm _ _)
    hsym hpsd (rootWeight_ratio _ (by omega) ε hε j) _ hμ hr hsmall
  intro k hk
  exact moment_row_bound W (N+1) (3*N+2) (by omega) (by omega) ε C hε hε1 hC B hdec k

end M12AllOrderWeightedCoercivity
#print axioms M12AllOrderWeightedCoercivity.quad_split
#print axioms M12AllOrderWeightedCoercivity.correction_lower
#print axioms M12AllOrderWeightedCoercivity.energy_of_coercive
#print axioms M12AllOrderWeightedCoercivity.summable_profile
#print axioms M12AllOrderWeightedCoercivity.sum_le_tsum_of_injOn
#print axioms M12AllOrderWeightedCoercivity.weighted_coercivity_general
#print axioms M12AllOrderWeightedCoercivity.momentKernel_symm
#print axioms M12AllOrderWeightedCoercivity.momentKernel_nonneg
#print axioms M12AllOrderWeightedCoercivity.rootWeight_self
#print axioms M12AllOrderWeightedCoercivity.inverse_power_ratio
#print axioms M12AllOrderWeightedCoercivity.rootWeight_ratio_ordered
#print axioms M12AllOrderWeightedCoercivity.rootWeight_ratio
#print axioms M12AllOrderWeightedCoercivity.moment_row_bound
#print axioms M12AllOrderWeightedCoercivity.theorem516_weighted_coercivity
