import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Units

/-!
# Eulerian Wormholes. Proposition 6R.7, equations (297) and (298)

Lean 4.19.0 and Mathlib v4.19.0. The final statements are eq297 and eq298.
The spectral model is the angular representation (254) of the bilateral frozen
operator. The energy functions are the closed forms (295) and (296).
See operator254, spectrum254, entry254, absolute_pairs and parameter_exists.
Only the physical domain α > 0 is required in the final identities.
The classical L-value is taken from Mathlib's hasSum_L_function_mod_four_eval_three.
-/

/-! ## Bilateral -/

namespace EulerianBilateral
open Real

noncomputable def cubic (k m : ℤ) : ℝ := 1 / (1 + 2 * (k : ℝ) - 4 * (m : ℝ)) ^ 3

noncomputable def parity (k : ℤ) : ℝ := (-1 : ℝ) ^ k

theorem odd_sign {k : ℤ} (ho : Odd k) : parity k = -1 := by
  obtain ⟨r, rfl⟩ := ho
  unfold parity
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  have he : Even (2*r) := ⟨r, two_mul r⟩
  rw [he.neg_one_zpow, one_mul]

theorem sign_cases (k : ℤ) : parity k = 1 ∨ parity k = -1 := by
  rcases Int.even_or_odd k with he | ho
  · exact Or.inl he.neg_one_zpow
  · exact Or.inr (odd_sign ho)

theorem permute (k : ℤ) :
    ∃ e : ℤ ≃ ℤ, ∀ m, cubic k m = parity k * cubic 0 (e m) := by
  rcases Int.even_or_odd k with he | ho
  · have h : parity k = 1 := he.neg_one_zpow
    obtain ⟨r, hr⟩ := he
    refine ⟨Equiv.addRight (-r), fun m => ?_⟩
    rw [h, one_mul, hr]
    change cubic (r+r) m = cubic 0 (m + -r)
    unfold cubic
    push_cast
    ring
  · have h : parity k = -1 := odd_sign ho
    obtain ⟨r, hr⟩ := ho
    refine ⟨Equiv.subLeft (r+1), fun m => ?_⟩
    rw [h, hr]
    change cubic (2*r+1) m = -1 * cubic 0 (r+1-m)
    unfold cubic
    push_cast
    have he : 1 + 2 * (2 * (r : ℝ) + 1) - 4 * (m : ℝ) =
        -(1 + 2 * (0 : ℝ) - 4 * ((r : ℝ) + 1 - m)) := by ring
    rw [he, (show Odd (3 : ℕ) from ⟨1, rfl⟩).neg_pow, div_neg, neg_one_mul]

theorem shift (hp : HasSum (cubic 0) (π^3/32)) (k : ℤ) :
    (∑' m, cubic k m) = parity k * (π^3/32) := by
  obtain ⟨e,h⟩ := permute k
  simp_rw [h]
  rw [tsum_mul_left, e.tsum_eq, hp.tsum_eq]

theorem absolute (c : ℤ → ℝ) (hc : Summable (fun k => |c k|))
    (hb : Summable (fun m => |cubic 0 m|)) :
    Summable (fun p : ℤ × ℤ => |c p.1 * cubic p.1 p.2|) := by
  have h (k : ℤ) : ∃ e : ℤ ≃ ℤ, ∀ m, |c k * cubic k m| = |c k| * |cubic 0 (e m)| := by
    obtain ⟨e,he⟩ := permute k
    refine ⟨e,fun m => ?_⟩
    rcases sign_cases k with h | h <;> simp [he,h,abs_mul]
  refine (summable_prod_of_nonneg (fun p => abs_nonneg _)).2 ⟨?_,?_⟩
  · intro k
    obtain ⟨e,he⟩ := h k
    simp_rw [he]
    exact (e.summable_iff.mpr hb).mul_left _
  · have row (k : ℤ) : (∑' m, |c k * cubic k m|) = |c k| * (∑' m, |cubic 0 m|) := by
      obtain ⟨e,he⟩ := h k
      simp_rw [he]
      rw [tsum_mul_left, e.tsum_eq (fun m => |cubic 0 m|)]
    simp_rw [row]
    exact hc.mul_right _

theorem lower (c : ℤ → ℝ) (hc : Summable (fun k => |c k|))
    (hb : Summable (fun m => |cubic 0 m|)) (hp : HasSum (cubic 0) (π^3/32)) :
    (∑' k, parity k * c k) = (32/π^3) * ∑' m, ∑' k, c k * cubic k m := by
  have hh : Summable (Function.uncurry (fun k m => c k * cubic k m)) := by
    apply Summable.of_norm
    simpa only [Function.uncurry,Real.norm_eq_abs] using absolute c hc hb
  rw [hh.tsum_comm]
  have row (k : ℤ) : (∑' m, c k * cubic k m) = (parity k * c k) * (π^3/32) := by
    rw [tsum_mul_left,shift hp]
    ring
  simp_rw [row]
  rw [tsum_mul_right]
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

theorem upper (c : ℤ → ℝ) (hc : Summable (fun k => |c k|))
    (hb : Summable (fun m => |cubic 0 m|)) (hp : HasSum (cubic 0) (π^3/32)) :
    (∑' k, c k) = (32/π^3) * ∑' m, ∑' k, parity k * c k * cubic k m := by
  have ha (k : ℤ) : |parity k * c k| = |c k| := by
    rcases sign_cases k with h | h <;> simp [h]
  have h2 (k : ℤ) : parity k * (parity k * c k) = c k := by
    rcases sign_cases k with h | h <;> simp [h]
  have ht := lower (fun k => parity k * c k) (by simp_rw [ha]; exact hc) hb hp
  simpa only [h2] using ht

theorem endpointFactor : 32 / π^3 = 4 * (2 / π)^3 := by ring

end EulerianBilateral

/-! ## Cubic -/

/- The input from Mathlib is the classical L-value at 3. The index set in
   the book is bilateral and contains no zero denominator. -/
namespace EulerianBilateral
open Real
noncomputable section

def oddIndex (m : ℤ) : ℕ := (1 - 4*m).natAbs

theorem oddIndex_injective : Function.Injective oddIndex := by
  intro m n h
  unfold oddIndex at h
  rw [Int.natAbs_eq_natAbs_iff] at h
  omega

theorem cubic_value : HasSum (cubic 0) (π^3 / 32) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ)^3 * sin (π * (n : ℝ) / 2)
  have hz : ∀ n ∉ Set.range oddIndex, f n = 0 := by
    intro n hn
    have hn2 : n = 2 * (n / 2) := by
      by_contra hd
      apply hn
      by_cases h : n % 4 = 1
      · refine ⟨-((n:ℤ) / 4), Int.natAbs_eq_iff.mpr ?_⟩
        omega
      · refine ⟨((n:ℤ) + 1) / 4, Int.natAbs_eq_iff.mpr ?_⟩
        omega
    have hv : π * (n : ℝ) / 2 = ↑(n / 2) * π := by
      have e : (n : ℝ) = 2 * ↑(n / 2) := by exact_mod_cast hn2
      rw [e]; ring
    simp [f, hv, sin_nat_mul_pi]
  have ht := (oddIndex_injective.hasSum_iff hz).mpr hasSum_L_function_mod_four_eval_three
  refine ht.congr_fun ?_
  intro m
  have hs : sin (π * (1 - 4*(m:ℝ)) / 2) = 1 := by
    rw [show π * (1 - 4*(m:ℝ)) / 2 = π/2 - m * (2*π) by ring,
      sin_sub_int_mul_two_pi, sin_pi_div_two]
  symm
  change 1 / (oddIndex m : ℝ)^3 * sin (π * (oddIndex m : ℝ) / 2) = cubic 0 m
  simp only [oddIndex, Int.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_one, Int.cast_mul,
    Int.cast_ofNat, cubic, Int.cast_zero, mul_zero, add_zero]
  rcases le_total 0 (1 - 4*(m:ℝ)) with h | h
  · rw [abs_of_nonneg h, hs, mul_one]
  · rw [abs_of_nonpos h, mul_neg, neg_div, sin_neg, hs, show (-(1 - 4 * (m:ℝ))) ^ 3 = -((1-4*(m:ℝ))^3) by ring, div_neg]
    ring

theorem cubic_abs : Summable (fun m => |cubic 0 m|) := cubic_value.summable.abs

theorem cubic_column (k : ℤ) : (∑' m, cubic k m) = parity k * (π^3/32) :=
  shift cubic_value k

end
end EulerianBilateral

/-! ## Fourier -/

/- A C¹ periodic multiplier suffices. Use Parseval on its derivative and
   summability of 1/k². Work with the unit circle in turns. -/
namespace EulerianBilateral
open Real Set MeasureTheory AddCircle
noncomputable section
abbrev Torus := AddCircle (1 : ℝ)

theorem square_coeff (F : C(Torus, ℂ)) : Summable (fun n : ℤ => ‖fourierCoeff F n‖ ^ 2) := by
  let g := ContinuousMap.toLp 2 haarAddCircle ℂ F
  have h := (lp.memℓp (fourierBasis.repr g)).summable (by norm_num)
  simp only [fourierBasis_repr, g, fourierCoeff_toLp] at h
  norm_num at h
  exact h

def periodize (f : ℝ → ℂ) (hc : Continuous f) (hp : f 0 = f 1) : C(Torus, ℂ) :=
  ⟨liftIco 1 0 f, liftIco_continuous (by simpa using hp) hc.continuousOn⟩

theorem periodize_coeff {f : ℝ → ℂ} (hc : Continuous f) (hp : f 0 = f 1) (k : ℤ) :
    fourierCoeff (periodize f hc hp) k = fourierCoeffOn zero_lt_one f k := by
  have h := fourierCoeff_liftIco_eq (T := (1:ℝ)) (a := 0) f k
  simp only [zero_add] at h
  exact h

theorem summable_coeff {f g : ℝ → ℂ} (hc : Continuous f) (hp : f 0 = f 1)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (he : g 0 = g 1) :
    Summable (fourierCoeff (periodize f hc hp)) := by
  let G := periodize g hg he
  have h2 := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  apply Summable.of_norm_bounded_eventually _ (h2.add (square_coeff G))
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with k hk
  rw [periodize_coeff, fourierCoeffOn_of_hasDerivAt zero_lt_one hk
        (fun t _ => hd t) (hg.intervalIntegrable 0 1), ← hp, sub_self,
        mul_zero, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul, zero_sub,
        ← periodize_coeff hg he]
  simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I,
    mul_one, Complex.norm_intCast]
  change 1 / (2 * π * |(k:ℝ)|) * ‖fourierCoeff G k‖ ≤
    1 / (k:ℝ)^2 + ‖fourierCoeff G k‖^2
  have hpos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hle : 1 / (2 * π * |(k:ℝ)|) ≤ 1 / |(k:ℝ)| := by
    apply one_div_le_one_div_of_le hpos
    exact le_mul_of_one_le_left hpos.le (by linarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
  rw [show (1:ℝ)/(k:ℝ)^2 = (1 / |(k:ℝ)|)^2 by rw [div_pow, sq_abs, one_pow]]
  nlinarith [sq_nonneg (1 / |(k:ℝ)| - ‖fourierCoeff G k‖),sq_nonneg (1 / |(k:ℝ)|),
    sq_nonneg ‖fourierCoeff G k‖]

def column (F : C(Torus, ℂ)) (k : ℤ) : ℝ := (fourierCoeff F (-k)).re

theorem column_summable {F : C(Torus, ℂ)} (h : Summable (fourierCoeff F)) :
    Summable (fun k => |column F k|) :=
  by
    have hs := Complex.hasSum_re ((Equiv.neg ℤ).hasSum_iff.mpr h.hasSum)
    exact hs.summable.abs

theorem recon {F : C(Torus, ℂ)} (h : Summable (fourierCoeff F)) :
    HasSum (fun k => parity k * column F k) (F (↑(1/2:ℝ))).re ∧
    HasSum (column F) (F (↑(0:ℝ))).re := by
  have hz (k : ℤ) : fourier (-k) (↑(0:ℝ) : Torus) = 1 := by simp [fourier_coe_apply]
  have ho (k : ℤ) : fourier (-k) (↑(1/2:ℝ) : Torus) = (parity k:ℂ) := by
    rw [fourier_neg, fourier_coe_apply]
    push_cast
    rw [show 2 * (π:ℂ) * Complex.I * k * (1/2) / 1 = k * (π * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    simp [parity]
  have hr (t : ℝ) := Complex.hasSum_re ((Equiv.neg ℤ).hasSum_iff.mpr
    (has_pointwise_sum_fourier_series_of_summable h (↑t)))
  constructor
  · refine (hr (1/2)).congr_fun fun k => ?_
    change parity k * column F k = (fourierCoeff F (-k) * fourier (-k) (↑(1/2:ℝ) : Torus)).re
    rw [ho]
    simp [column, mul_comm]
  · refine (hr 0).congr_fun fun k => ?_
    simp [Function.comp, smul_eq_mul, hz, column]
end
end EulerianBilateral

/-! ## Langevin -/

/- Moments of the exponential tilt give a regular definition at zero. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 650000

def moment (n : ℕ) (x : ℝ) := ∫ t in (-1:ℝ)..1, t^n * exp (x*t)

theorem dmoment (n : ℕ) (x : ℝ) :
    HasDerivAt (moment n) (moment (n+1) x) x := by
  let F := fun k : ℕ => fun y t : ℝ => t^k * exp (y*t)
  have hc (k : ℕ) (y : ℝ) : Continuous (F k y) := by unfold F; fun_prop
  have hd (y t : ℝ) : HasDerivAt (fun z => F n z t) (F (n+1) y t) y := by
    convert (((hasDerivAt_id' y).mul_const t).exp.const_mul (t^n)) using 1
    unfold F
    ring
  have hk : IsCompact ((Icc (x-1) (x+1)) ×ˢ (Icc (-1:ℝ) 1)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (f := fun p => F (n+1) p.1 p.2) (by unfold F; fun_prop)
  have hi (k : ℕ) (y : ℝ) : Integrable (F k y) (volume.restrict (Ioc (-1) 1)) :=
    (hc k y).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold moment
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F n) (F' := F (n+1))
    (bound := fun _ => C) (x₀ := x) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun y => (hi n y).aestronglyMeasurable) (hi n x)
    (hi (n+1) x).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht y hy => hC (y,t)
      ⟨?_, Ioc_subset_Icc_self ht⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith,by linarith⟩
  · exact ae_of_all _ (fun t y _ => hd y t)

theorem smooth_moment (n : ℕ) : ContDiff ℝ 2 (moment n) := by
  have hd (i : ℕ) : Differentiable ℝ (moment i) := fun x => (dmoment i x).differentiableAt
  have he (i : ℕ) : deriv (moment i) = moment (i+1) := funext fun x => (dmoment i x).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hd n, by simp, ?_⟩
  rw [he]
  exact contDiff_one_iff_deriv.mpr ⟨hd _, by rw [he]; exact (hd _).continuous⟩

theorem mass_pos (x : ℝ) : 0 < moment 0 x := by
  unfold moment
  simp only [pow_zero, one_mul]
  refine intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun t _ => (exp_pos _).le) ?_
  exact ⟨0, by norm_num, exp_pos _⟩

theorem mass_sinh (x : ℝ) : x * moment 0 x = 2 * sinh x := by
  have he (t : ℝ) : HasDerivAt (fun u => exp (x*u)) (x * exp (x*t)) t := by
    convert ((hasDerivAt_id' t).const_mul x).exp using 1
    ring
  unfold moment
  simp only [pow_zero, one_mul, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    ((show Continuous (fun t => x * exp (x*t)) by fun_prop).intervalIntegrable ..)]
  simp [Real.sinh_eq]
  ring

theorem first_cosh (x : ℝ) : moment 0 x + x * moment 1 x = 2 * cosh x := by
  have h := (hasDerivAt_id' x).mul (dmoment 0 x)
  have h' : HasDerivAt (fun u => u * moment 0 u) (2*cosh x) x := by
    simp_rw [mass_sinh]
    exact (hasDerivAt_sinh x).const_mul 2
  simpa using h.unique h'

def L (x : ℝ) : ℝ := moment 1 x / moment 0 x

theorem smoothL : ContDiff ℝ 2 L :=
  (smooth_moment 1).div (smooth_moment 0) (fun x => (mass_pos x).ne')

theorem closedL {x : ℝ} (h : x ≠ 0) : L x = cosh x / sinh x - 1 / x := by
  have hh : sinh x ≠ 0 := sinh_ne_zero.mpr h
  unfold L
  field_simp [hh,h,(mass_pos x).ne']
  linear_combination (sinh x) * first_cosh x - cosh x * mass_sinh x

theorem moment_zero (n : ℕ) : moment n 0 =
    ((1:ℝ)^(n+1) - (-1:ℝ)^(n+1)) / (n+1) := by
  simp [moment, integral_pow]

@[simp] theorem Lzero : L 0 = 0 := by norm_num [L, moment_zero]

theorem dL (x : ℝ) : HasDerivAt L (deriv L x) x :=
  (smoothL.differentiable (by decide) x).hasDerivAt

@[simp] theorem slope_zero : deriv L 0 = 1/3 := by
  have h := ((dmoment 1 0).div (dmoment 0 0) (mass_pos 0).ne').deriv
  unfold L
  rw [h]
  norm_num [moment_zero]

theorem slope_formula {x : ℝ} (h : x ≠ 0) :
    deriv L x = 1 / x^2 - 1 / sinh x^2 := by
  have hs := sinh_ne_zero.mpr h
  have ht := ((hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs).sub
    ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h)
  rw [(ht.congr_of_eventuallyEq (f₁ := L)
    ((eventually_ne_nhds h).mono (fun _ hu => closedL hu))).deriv]
  rw [← sq, ← sq]
  have hq := cosh_sq_sub_sinh_sq x
  rw [show sinh x ^ 2 - cosh x ^ 2 = -1 by linarith]
  ring

end
end EulerianBilateral

/-! ## Inverse -/

/- Invert the moment ratio on the entire open physical band. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 550000

theorem slope_pos (x : ℝ) : 0 < deriv L x := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  rw [slope_formula hx, sub_pos]
  apply one_div_lt_one_div_of_lt (sq_pos_of_ne_zero hx)
  rcases lt_or_gt_of_ne hx with h | h
  · nlinarith [sinh_lt_self_iff.mpr h]
  · nlinarith [self_lt_sinh_iff.mpr h]

theorem L_mono : StrictMono L := strictMono_of_deriv_pos slope_pos

def invL : ℝ → ℝ := Function.invFun L

@[simp] theorem invL_left (x : ℝ) : invL (L x) = x :=
  Function.leftInverse_invFun L_mono.injective x

@[simp] theorem invL_zero : invL 0 = 0 := by simpa using invL_left 0

theorem range_L {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) : ∃ x, L x = y := by
  let b := 1 / (1-y)
  have hb : 0 < b := one_div_pos.mpr (sub_pos.mpr hu)
  have hl : 1 < cosh b / sinh b := by
    rw [one_lt_div (sinh_pos_iff.mpr hb)]
    exact sub_pos.mp ((cosh_sub_sinh b).symm ▸ exp_pos (-b) : 0 < cosh b - sinh b)
  have he : 1 / b = 1-y := by simp [b]
  have hi : y ∈ Icc (L 0) (L b) := by
    rw [Lzero, closedL hb.ne', he]
    exact ⟨hy, by linarith⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hb.le smoothL.continuous.continuousOn hi
  exact ⟨x,hx⟩

theorem invL_right {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) : L (invL y) = y :=
  Function.invFun_eq (range_L hy hu)

theorem invL_mono {s t : ℝ} (hs : 0 ≤ s) (ht : t < 1) (hst : s ≤ t) :
    invL s ≤ invL t := by
  apply L_mono.le_iff_le.mp
  rwa [invL_right hs (hst.trans_lt ht), invL_right (hs.trans hst) ht]

theorem invL_nonneg {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) : 0 ≤ invL s := by
  simpa using invL_mono le_rfl ht hs

theorem dinvL {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) :
    HasDerivAt invL (1 / deriv L (invL y)) y := by
  obtain ⟨x,rfl⟩ := range_L hy hu
  rw [invL_left, one_div]
  exact ((smoothL.contDiffAt.hasStrictDerivAt (x := x) (by decide)).to_local_left_inverse
    (slope_pos x).ne' (g := invL) (Eventually.of_forall invL_left)).hasDerivAt

/-- The reciprocal variance difference at Langevin coordinate y. -/
def R (y : ℝ) := 1 / deriv L (invL y)
def R' (y : ℝ) := -(deriv (deriv L) (invL y) * R y) / (deriv L (invL y))^2

theorem smoothSlope : ContDiff ℝ 1 (deriv L) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp smoothL).2.2

theorem dR {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) : HasDerivAt R (R' y) y := by
  have hd := (smoothSlope.differentiable le_rfl (invL y)).hasDerivAt.comp y (dinvL hy hu)
  unfold R' R
  simpa [Function.comp_def] using
    (hasDerivAt_const y (1:ℝ)).div hd (slope_pos (invL y)).ne'

theorem contR' {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) : ContinuousAt R' y := by
  have hi := (dinvL hy hu).continuousAt
  exact (((smoothSlope.continuous_deriv le_rfl).continuousAt.comp hi).mul
    (dR hy hu).continuousAt).neg.div
      ((smoothSlope.continuous.continuousAt.comp hi).pow 2) (pow_ne_zero 2 (slope_pos _).ne')

theorem contR {a : ℝ} (ha : a < 1) : ContinuousOn R (Icc 0 a) :=
  fun _ h => (dR h.1 (h.2.trans_lt ha)).continuousAt.continuousWithinAt

@[simp] theorem Rzero : R 0 = 3 := by norm_num [R]
end
end EulerianBilateral

/-! ## Order -/

/- Concavity of the Langevin function on the positive half-line.
   Use the tilted mass to remove the zero in the auxiliary quotient. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem positive_from_zero {g : ℝ → ℝ} (hc : Continuous g) (hz : g 0 = 0)
    (hd : ∀ x : ℝ, 0 < x → 0 < deriv g x) {x : ℝ} (hx : 0 < x) : 0 < g x := by
  have hm : StrictMonoOn g (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hc.continuousOn (by rw [interior_Ici]; exact hd)
  simpa [hz] using hm (left_mem_Ici) hx.le hx

theorem aux_pos {x : ℝ} (hx : 0 < x) :
    0 < x*(3+2*sinh x^2)-3*sinh x*cosh x := by
  have h (y : ℝ) (hy : 0 < y) : 0 < y*cosh y - sinh y := by
    have hL : 0 < L y := by simpa using L_mono hy
    rw [closedL hy.ne', sub_pos, div_lt_div_iff₀ hy (sinh_pos_iff.mpr hy)] at hL
    linarith
  refine positive_from_zero (g := fun u => u*(3+2*sinh u^2)-3*sinh u*cosh u)
    (by fun_prop) (by simp) ?_ hx
  intro y hy
  have he := ((hasDerivAt_id' y).mul
    (((hasDerivAt_sinh y).pow 2).const_mul 2 |>.const_add 3)).sub
      (((hasDerivAt_sinh y).const_mul 3).mul (hasDerivAt_cosh y))
  rw [he.deriv]
  have hp := mul_pos (sinh_pos_iff.mpr hy) (h y hy)
  norm_num
  nlinarith [cosh_sq_sub_sinh_sq y]

theorem cubic_hyperbolic {x : ℝ} (hx : 0 < x) : x^3 * cosh x < sinh x^3 := by
  let g := fun u => (moment 0 u / 2)^3 / cosh u
  have hc : Continuous g := ((smooth_moment 0).continuous.div_const 2 |>.pow 3).div
    continuous_cosh (fun y => (cosh_pos y).ne')
  have hg (u : ℝ) (hu : u ≠ 0) : g u = (sinh u / u)^3 / cosh u := by
    unfold g
    rw [show moment 0 u / 2 = sinh u / u by field_simp; nlinarith [mass_sinh u]]
  have hm : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    rw [interior_Ici]
    intro y hy
    change 0 < y at hy
    have he := ((((hasDerivAt_sinh y).div (hasDerivAt_id' y) hy.ne').pow 3).div
        (hasDerivAt_cosh y) (cosh_pos y).ne').congr_of_eventuallyEq
        (f₁ := g) ((eventually_ne_nhds hy.ne').mono (fun _ ht => hg _ ht))
    have eq : deriv g y = sinh y^2 * (y*(3+2*sinh y^2)-3*sinh y*cosh y) /
        (y^4 * cosh y^2) := by
      rw [he.deriv]
      field_simp [(cosh_pos y).ne', hy.ne']
      linear_combination (3 * sinh y^2 * cosh y^2 * y^8) * cosh_sq_sub_sinh_sq y
    rw [eq]
    exact div_pos (mul_pos (sq_pos_of_pos (sinh_pos_iff.mpr hy)) (aux_pos hy))
      (mul_pos (pow_pos hy _) (sq_pos_of_pos (cosh_pos _)))
  have h0 : g 0 = 1 := by norm_num [g, moment_zero]
  have h := hm left_mem_Ici hx.le hx
  rw [h0, hg x hx.ne', one_lt_div (cosh_pos _), div_pow,
    lt_div_iff₀ (pow_pos hx _)] at h
  rwa [mul_comm]

theorem slope_order : StrictAntiOn (deriv L) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (smoothSlope.continuous.continuousOn)
  rw [interior_Ici]
  intro x hx
  change 0 < x at hx
  have hs := sinh_pos_iff.mpr hx
  have he := (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne')).sub
    ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_sinh x).pow 2) (pow_ne_zero 2 hs.ne'))).congr_of_eventuallyEq
     (f₁ := deriv L) ((eventually_ne_nhds hx.ne').mono (fun _ ht => slope_formula ht))
  have eq : deriv (deriv L) x = 2 * (x^3 * cosh x - sinh x^3) / (x^3 * sinh x^3) := by
    rw [he.deriv]
    field_simp [hs.ne', hx.ne']
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (sub_neg.mpr (cubic_hyperbolic hx))) (mul_pos (pow_pos hx _) (pow_pos hs _))

theorem R_order {s t : ℝ} (hs : 0 ≤ s) (ht : t < 1) (hst : s ≤ t) : R s ≤ R t :=
  one_div_le_one_div_of_le (slope_pos _) (slope_order.antitoneOn
    (invL_nonneg hs (hst.trans_lt ht)) (invL_nonneg (hs.trans hst) ht)
    (invL_mono hs ht hst))

end
end EulerianBilateral

/-! ## Radius -/

/- Angular coordinates are in turns. At fixed s>0 the speed of the
   radius is bounded independently of s, even as s tends to zero. -/
namespace EulerianBilateral
open Real Set
noncomputable section
set_option maxHeartbeats 550000

def rad (x s : ℝ) := √(s^2 + (1-s^2) * cos (π*x)^2)
def speed (x s : ℝ) := -(1-s^2) * sin (π*x) * π * cos (π*x) / rad x s

theorem rad_bounds (x : ℝ) {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) :
    s ≤ rad x s ∧ rad x s ≤ 1 ∧ |cos (π*x)| ≤ rad x s := by
  have hs : 0 ≤ 1 - s^2 := by nlinarith [h.1,h.2]
  have hc := cos_sq_le_one (π*x)
  have hp := mul_nonneg hs (sq_nonneg (cos (π*x)))
  have hz : 0 ≤ s^2 + (1-s^2)*cos (π*x)^2 := by positivity
  unfold rad
  constructor
  · exact (sqrt_sq h.1).symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_right hp))
  constructor
  · exact (sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [mul_le_of_le_one_right hs hc]⟩)
  · rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [mul_le_of_le_one_right (sq_nonneg s) hc])

theorem rad_pos (x : ℝ) {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) :
    0 < rad x s := h.1.trans_le (rad_bounds x (Ioc_subset_Icc_self h)).1

theorem drad (x : ℝ) {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (fun t => rad t s) (speed x s) x := by
  have hz : 0 < s^2 + (1-s^2)*cos (π*x)^2 := sqrt_pos.mp (rad_pos x h)
  have hd := (((((hasDerivAt_id' x).const_mul π).cos.pow 2).const_mul
    (1-s^2)).const_add (s^2)).sqrt hz.ne'
  convert hd using 1
  unfold speed rad
  ring

theorem speed_bound (x : ℝ) {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) :
    |speed x s| ≤ π := by
  have hs : 0 ≤ 1 - s^2 := by nlinarith [h.1,h.2]
  have hr := rad_pos x h
  have hc := (rad_bounds x (Ioc_subset_Icc_self h)).2.2
  unfold speed
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_pos pi_pos]
  have ht : (1-s^2) * |sin (π*x)| ≤ 1 :=
    (mul_le_of_le_one_right hs (abs_sin_le_one _)).trans (by nlinarith [sq_nonneg s])
  exact mul_le_mul ((mul_le_mul_of_nonneg_right ht pi_pos.le).trans (one_mul π).le)
    hc (abs_nonneg _) pi_pos.le

@[simp] theorem rad0 (s : ℝ) : rad 0 s = 1 := by simp [rad]
@[simp] theorem rad1 (s : ℝ) : rad 1 s = 1 := by simp [rad]
theorem radHalf {s : ℝ} (hs : 0 ≤ s) : rad (1/2) s = s := by
  unfold rad
  rw [show π * (1/2) = π/2 by ring, cos_pi_div_two]
  simp [sqrt_sq hs]

def rect := Ioc (0:ℝ) (π/2) ×ˢ Ioc (0:ℝ) 1
def closedRect := Icc (0:ℝ) (π/2) ×ˢ Icc (0:ℝ) 1
theorem rect_sub : rect ⊆ closedRect := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
theorem rect_meas : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioc
theorem rect_compact : IsCompact closedRect := isCompact_Icc.prod isCompact_Icc

def arg (a x : ℝ) (p : ℝ × ℝ) := 2*a*sin p.1 * rad x p.2

theorem arg_range {a : ℝ} (ha : 0 < a) (x : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedRect) :
    arg a x p ∈ Icc 0 (2*a) := by
  have ht := sin_nonneg_of_nonneg_of_le_pi hp.1.1 (hp.1.2.trans (by linarith [pi_pos]))
  have hr := (rad_bounds x hp.2).2.1
  have hn : 0 ≤ rad x p.2 := sqrt_nonneg _
  unfold arg
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) hr).trans
    (mul_le_of_le_one_right (by positivity) (sin_le_one _))⟩

end
end EulerianBilateral

/-! ## Symbol -/

/- The reduced angular multiplier of the frozen operator.
   Its normalization is 4/π times the average of f' in the radial variable. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 650000

def density (a x : ℝ) (p : ℝ × ℝ) := R (arg a x p)
def densityD (a x : ℝ) (p : ℝ × ℝ) :=
  R' (arg a x p) * (2*a*sin p.1 * speed x p.2)
def μ : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).restrict rect
def G (a x : ℝ) := (16/π) * ∫ p, density a x p ∂μ
def GD (a x : ℝ) := (16/π) * ∫ p, densityD a x p ∂μ

variable {a : ℝ} (ha : 0 < a) (hb : 2*a < 1)
include ha hb
theorem c_density (x : ℝ) : ContinuousOn (density a x) closedRect :=
  (contR hb).comp (f := arg a x) (by unfold arg rad; fun_prop) (fun _ h => arg_range ha x h)

theorem int_density (x : ℝ) : Integrable (density a x) μ :=
  ((c_density ha hb x).integrableOn_compact
    (μ := (volume : Measure ℝ).prod volume) rect_compact).mono_set rect_sub

theorem c_densityD (x : ℝ) : ContinuousOn (densityD a x) rect := by
  intro p hp
  have hy := arg_range ha x (rect_sub hp)
  have hd : ContinuousAt (arg a x) p := by unfold arg rad; fun_prop
  have hv : ContinuousAt (fun q : ℝ × ℝ => speed x q.2) p := by
    unfold speed
    apply ContinuousAt.div
    · fun_prop
    · unfold rad; fun_prop
    · exact (rad_pos x hp.2).ne'
  exact (((contR' hy.1 (hy.2.trans_lt hb)).comp hd).mul
    ((show ContinuousAt (fun q : ℝ × ℝ => 2*a*sin q.1) p by fun_prop).mul hv)).continuousWithinAt

theorem speed_cont (x : ℝ) {p : ℝ × ℝ} (hp : p ∈ rect) :
    ContinuousAt (fun t => densityD a t p) x := by
  have hy := arg_range ha x (rect_sub hp)
  have hd : ContinuousAt (fun t => arg a t p) x := by unfold arg rad; fun_prop
  have hv : ContinuousAt (fun t => speed t p.2) x := by
    unfold speed
    apply ContinuousAt.div
    · fun_prop
    · unfold rad; fun_prop
    · exact (rad_pos x hp.2).ne'
  have hd' : ContinuousAt (fun t => R' (arg a t p)) x :=
    ContinuousAt.comp (f := fun t => arg a t p) (x := x) (contR' hy.1 (hy.2.trans_lt hb)) hd
  exact hd'.mul (continuousAt_const.mul hv)

theorem d_density (x : ℝ) {p : ℝ × ℝ} (hp : p ∈ rect) :
    HasDerivAt (fun t => density a t p) (densityD a x p) x := by
  have hy := arg_range ha x (rect_sub hp)
  exact (dR hy.1 (hy.2.trans_lt hb)).comp x ((drad x hp.2).const_mul (2*a*sin p.1))

theorem uniform_bound :
    ∃ C : ℝ, ∀ p ∈ rect, ∀ x : ℝ, ‖densityD a x p‖ ≤ C := by
  have hc : ContinuousOn R' (Icc 0 (2*a)) :=
    fun _ h => (contR' h.1 (h.2.trans_lt hb)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M*(1*π), fun p hp x => ?_⟩
  have h₁ := hM _ (arg_range ha x (rect_sub hp))
  have h₂ : |2*a*sin p.1| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*a)]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans hb.le
  unfold densityD
  rw [norm_mul, norm_mul]
  exact mul_le_mul h₁ (mul_le_mul h₂ (speed_bound x hp.2) (norm_nonneg _) zero_le_one)
    (by positivity) ((norm_nonneg _).trans h₁)

theorem regular_G : (∀ x, HasDerivAt (G a) (GD a x) x) ∧ Continuous (GD a) := by
  obtain ⟨C,hC⟩ := uniform_bound ha hb
  have hi : Integrable (fun _ : ℝ × ℝ => C) μ :=
    ((continuous_const (y := C)).continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume) rect_compact).mono_set rect_sub
  have he : ∀ᵐ p ∂μ, p ∈ rect := ae_restrict_mem rect_meas
  have hm (x : ℝ) : AEStronglyMeasurable (densityD a x) μ :=
    (c_densityD ha hb x).aestronglyMeasurable rect_meas
  constructor
  · intro x
    refine HasDerivAt.const_mul (16/π) ?_
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := density a) (F' := densityD a) (x₀ := x) (by norm_num : (0:ℝ) < 1)
      (Eventually.of_forall fun t => (int_density ha hb t).aestronglyMeasurable)
      (int_density ha hb x) (hm x) ?_ hi ?_).2
    · exact he.mono (fun p hp t _ => hC p hp t)
    · exact he.mono (fun p hp t _ => d_density ha hb t hp)
  · apply continuous_iff_continuousAt.mpr
    intro x
    refine continuousAt_const.mul (continuousAt_of_dominated (F := densityD a)
      (Eventually.of_forall hm) ?_ hi ?_)
    · exact Eventually.of_forall fun t => he.mono (fun p hp => hC p hp t)
    · exact he.mono (fun p hp => speed_cont ha hb x hp)
omit ha hb in
theorem ends_G (a : ℝ) : G a 0 = G a 1 ∧ GD a 0 = GD a 1 := by
  simp [G, GD, density, densityD, arg, speed]

theorem G_order (x : ℝ) : G a (1/2) ≤ G a x ∧ G a x ≤ G a 0 := by
  have h (p : ℝ × ℝ) (hp : p ∈ rect) :
      density a (1/2) p ≤ density a x p ∧ density a x p ≤ density a 0 p := by
    have hr := rect_sub hp
    have hrx := rad_bounds x hr.2
    have ht := sin_nonneg_of_nonneg_of_le_pi hr.1.1 (hr.1.2.trans (by linarith [pi_pos]))
    have he (s t : ℝ) (hle : rad s p.2 ≤ rad t p.2) : density a s p ≤ density a t p :=
      R_order (arg_range ha s hr).1 ((arg_range ha t hr).2.trans_lt hb)
        (mul_le_mul_of_nonneg_left hle (by positivity))
    exact ⟨he _ _ (by rw [radHalf hr.2.1]; exact hrx.1),
      he _ _ (by rw [rad0]; exact hrx.2.1)⟩
  have he : ∀ᵐ p ∂μ, p ∈ rect := ae_restrict_mem rect_meas
  exact ⟨mul_le_mul_of_nonneg_left (integral_mono_ae (int_density ha hb _) (int_density ha hb _)
      (he.mono (fun p hp => (h p hp).1))) (by positivity),
    mul_le_mul_of_nonneg_left (integral_mono_ae (int_density ha hb _) (int_density ha hb _)
      (he.mono (fun p hp => (h p hp).2))) (by positivity)⟩

end
end EulerianBilateral

/-! ## Energy -/

/- Equations (295) and (296) as functions, including the continuous
   limits used for the endpoint integrands. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 650000

def W (u : ℝ) := if u = 0 then (1:ℝ)/3 else 1 - 2 * L u / u
def V (u : ℝ) := deriv L u
def uTheta (a θ : ℝ) := invL (2*a*sin θ)

theorem average_R {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (∫ s in (0:ℝ)..1, R (z*s)) = 2 * (1 / (1 - W (invL z))) := by
  by_cases h : z = 0
  · norm_num [h, W]
  have hy : invL z ≠ 0 := by
    intro he
    have hh := invL_right hz hz'
    rw [he,Lzero] at hh
    exact h hh.symm
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : z*s ∈ Icc 0 z :=
    ⟨mul_nonneg hz hs.1,mul_le_of_le_one_right hz hs.2⟩
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => invL (z*t) / z) (R (z*s)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have ht := hi s hs
    have hk := ((dinvL ht.1 (ht.2.trans_lt hz')).comp s
      ((hasDerivAt_id' s).const_mul z)).div_const z
    simpa only [Function.comp_def, mul_one, mul_div_cancel_right₀ _ h, R] using hk
  have hc : ContinuousOn (fun t => R (z*t)) (Icc (0:ℝ) 1) :=
    (contR hz').comp (f := fun t => z*t) (by fun_prop) (fun _ hs => hi _ hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))]
  rw [mul_one, mul_zero, invL_zero, zero_div, sub_zero, W, if_neg hy, invL_right hz hz']
  field_simp
  ring

variable {a : ℝ} (ha : 0 < a) (hb : 2*a < 1)
include ha hb
theorem G_iterated (x : ℝ) :
    G a x = (16/π) * ∫ θ in (0:ℝ)..π/2, ∫ s in (0:ℝ)..1, density a x (θ,s) := by
  unfold G μ rect
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  rw [setIntegral_prod _ (int_density ha hb x)]

theorem lower_energy :
    G a (1/2) = (32/π) * ∫ θ in (0:ℝ)..π/2, 1 / (1-W (uTheta a θ)) := by
  rw [G_iterated ha hb]
  have he (θ : ℝ) (hθ : θ ∈ uIcc (0:ℝ) (π/2)) :
      (∫ s in (0:ℝ)..1, density a (1/2) (θ,s)) = 2 * (1 / (1-W (uTheta a θ))) := by
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)] at hθ
    have ht := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [pi_pos]))
    have hz : 2*a*sin θ < 1 :=
      (mul_le_of_le_one_right (by positivity) (sin_le_one _)).trans_lt hb
    unfold uTheta
    rw [← average_R (by positivity) hz]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only [density,arg,radHalf hs.1]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul]
  ring

theorem upper_energy :
    G a 0 = (16/π) * ∫ θ in (0:ℝ)..π/2, 1 / V (uTheta a θ) := by
  rw [G_iterated ha hb]
  simp [density,arg,R,V,uTheta]

end
end EulerianBilateral

/-! ## Rotation -/

/- Reducing (254) by two elementary integrations by parts. We use
   cos(π x)² = p and write the angular averages on the first quadrant.
   At p=0 use the continuous extension of β in s. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 850000

def beta (x s : ℝ) := if cos (π*x) = 0 then (1:ℝ)
  else s^2 * (1-cos (π*x)^2) / rad x s ^ 2

theorem beta_cont (x : ℝ) : ContinuousOn (beta x) (Icc (0:ℝ) 1) := by
  unfold beta
  by_cases h : cos (π*x) = 0
  · simp [h,continuousOn_const]
  simp only [h, if_false]
  apply ContinuousOn.div
  · fun_prop
  · unfold rad; fun_prop
  · intro s hs
    exact pow_ne_zero 2 ((abs_pos.mpr h).trans_le (rad_bounds x hs).2.2).ne'

theorem rad_sq (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    rad x s ^ 2 = cos (π*x)^2 + s^2 * (1-cos (π*x)^2) := by
  have ht : 0 ≤ 1 - s^2 := by nlinarith [hs.1,hs.2]
  unfold rad
  rw [sq_sqrt (by positivity)]
  ring

theorem beta_eq (x : ℝ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    beta x s = s^2 * (1-cos (π*x)^2) / rad x s ^ 2 := by
  unfold beta
  split_ifs with h
  · rw [rad_sq x (Ioc_subset_Icc_self hs),h]
    have h' := hs.1.ne'
    simp [h']
  · rfl

theorem gamma_eq (x : ℝ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    1 - 2 * beta x s = (cos (π*x)^2 - s^2*(1-cos (π*x)^2)) / rad x s^2 := by
  rw [beta_eq x hs]
  field_simp [(rad_pos x hs).ne']
  rw [rad_sq x (Ioc_subset_Icc_self hs)]
  ring

theorem radial_deriv (x : ℝ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (rad x) (beta x s * rad x s / s) s := by
  have hr := (rad_pos x hs).ne'
  have hp := hs.1.ne'
  have hz : 0 < s^2 + (1-s^2)*cos (π*x)^2 := sqrt_pos.mp (rad_pos x hs)
  have d := (((hasDerivAt_id' s).pow 2).add
    ((((hasDerivAt_id' s).pow 2).const_sub 1).mul_const (cos (π*x)^2))).sqrt hz.ne'
  convert d using 1
  rw [beta_eq x hs]
  change s^2 * _ / rad x s ^2 * rad x s / s = _ / (2*rad x s)
  field_simp [hr,hp]
  ring

def J (a x : ℝ) (p : ℝ × ℝ) :=
  cos p.1 ^ 2 * (density a x p + beta x p.2 * arg a x p * R' (arg a x p))
def rot (a x : ℝ) (p : ℝ × ℝ) :=
  (1 + (1-2*beta x p.2) * (2*sin p.1 ^ 2-1)) * density a x p
def Phi (a : ℝ) := 1/π * ∫ θ in (0:ℝ)..π/2, a*sin θ * (2*invL (2*a*sin θ))
def original254 (a x : ℝ) := 4*Phi a/a^2 + 8/π * ∫ s in (0:ℝ)..1,
  ∫ θ in (0:ℝ)..π/2, rot a x (θ,s)

variable {a : ℝ} (ha : 0 < a) (hb : 2*a < 1)
include ha hb
theorem cJ (x : ℝ) : ContinuousOn (J a x) closedRect := by
  have hd := c_density ha hb x
  have hr : ContinuousOn (fun p => R' (arg a x p)) closedRect := by
    refine ContinuousOn.comp (g := R') (f := arg a x) (t := Icc 0 (2*a)) ?_ ?_ ?_
    · exact fun y h => (contR' h.1 (h.2.trans_lt hb)).continuousWithinAt
    · unfold arg rad; fun_prop
    · exact fun p h => arg_range ha x h
  have ht : ContinuousOn (fun p => beta x p.2) closedRect :=
    (beta_cont x).comp continuous_snd.continuousOn (fun _ h => h.2)
  apply ContinuousOn.mul (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => cos p.1 ^ 2) closedRect)
  exact hd.add ((ht.mul (show ContinuousOn (arg a x) closedRect by unfold arg rad; fun_prop)).mul hr)

theorem crot (x : ℝ) : ContinuousOn (rot a x) closedRect := by
  have ht : ContinuousOn (fun p => beta x p.2) closedRect :=
    (beta_cont x).comp continuous_snd.continuousOn (fun _ h => h.2)
  unfold rot
  apply ContinuousOn.mul _ (c_density ha hb x)
  fun_prop

theorem J_radial (x : ℝ) {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    (∫ s in (0:ℝ)..1, J a x (θ,s)) = cos θ^2 * R (2*a*sin θ) := by
  let B := fun s => s * cos θ^2 * density a x (θ,s)
  have hq : MapsTo (fun s => (θ,s)) (Icc (0:ℝ) 1) closedRect := fun _ h => ⟨ht,h⟩
  have hc : ContinuousOn B (Icc (0:ℝ) 1) :=
    (continuousOn_id.mul continuousOn_const).mul
      ((c_density ha hb x).comp (by fun_prop) hq)
  have hi : IntervalIntegrable (fun s => J a x (θ,s)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact (cJ ha hb x).comp (by fun_prop) hq)
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt B (J a x (θ,s)) s := by
    have he := arg_range ha x (hq (Ioo_subset_Icc_self hs))
    have h₁ := (dR he.1 (he.2.trans_lt hb)).comp s
      ((radial_deriv x (Ioo_subset_Ioc_self hs)).const_mul (2*a*sin θ))
    have h₂ := ((hasDerivAt_id' s).mul_const (cos θ^2)).mul h₁
    convert h₂ using 1
    simp only [J,density,arg,Function.comp_apply]
    field_simp [hs.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp [B,density,arg,rad]

theorem J_angular (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ θ in (0:ℝ)..π/2, J a x (θ,s)) =
      ∫ θ in (0:ℝ)..π/2, density a x (θ,s) - rot a x (θ,s)/2 := by
  let H := fun t => beta x s * sin t * cos t * density a x (t,s)
  let D := fun t => J a x (t,s) - (density a x (t,s) - rot a x (t,s)/2)
  have hπ : (0:ℝ) ≤ π/2 := by positivity
  have hm : MapsTo (fun t => (t,s)) (uIcc 0 (π/2)) closedRect := by
    rw [uIcc_of_le hπ]
    exact fun t h => ⟨h,hs⟩
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (π/2)) : HasDerivAt H (D t) t := by
    have he := arg_range ha x (hm ht)
    have h₁ := (dR he.1 (he.2.trans_lt hb)).comp t
      (((hasDerivAt_sin t).const_mul (2*a)).mul_const (rad x s))
    have h₂ := (((hasDerivAt_sin t).const_mul (beta x s)).mul (hasDerivAt_cos t)).mul h₁
    convert h₂ using 1
    simp only [D,J,rot,density,arg,Function.comp_apply]
    linear_combination ((1-beta x s) * R (2*a*sin t*rad x s)) * sin_sq_add_cos_sq t
  have hi := ((cJ ha hb x).comp (by fun_prop) hm).intervalIntegrable (μ := volume)
  have hh := (((c_density ha hb x).comp (by fun_prop) hm).sub
    (((crot ha hb x).comp (by fun_prop) hm).div_const 2)).intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hh)
  simp only [D, H, cos_pi_div_two,sin_zero,mul_zero,zero_mul,sub_zero] at he
  apply sub_eq_zero.mp
  exact (intervalIntegral.integral_sub hi hh).symm.trans he

end
end EulerianBilateral

/-! ## Reduction -/

namespace EulerianBilateral
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem Fubini_s {F : ℝ × ℝ → ℝ} (hi : Integrable F μ) :
    (∫ p, F p ∂μ) = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..π/2, F (t,s) := by
  unfold μ rect at hi ⊢
  rw [← Measure.prod_restrict] at hi ⊢
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  exact integral_prod_symm F hi

theorem Fubini_t {F : ℝ × ℝ → ℝ} (hi : Integrable F μ) :
    (∫ p, F p ∂μ) = ∫ t in (0:ℝ)..π/2, ∫ s in (0:ℝ)..1, F (t,s) := by
  unfold μ rect at hi ⊢
  rw [← Measure.prod_restrict] at hi ⊢
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  exact integral_prod F hi

theorem int_rect {F : ℝ × ℝ → ℝ} (hc : ContinuousOn F closedRect) : Integrable F μ :=
  (hc.integrableOn_compact (μ := (volume : Measure ℝ).prod volume) rect_compact).mono_set rect_sub

def diag (a t : ℝ) := cos t^2 * R (2*a*sin t)
def massTerm (a t : ℝ) := a*sin t * (2*invL (2*a*sin t))

theorem z_bounds {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/2)) :
    2*a*sin t ∈ Icc 0 (2*a) := by
  have hp := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (sin_le_one _)⟩

theorem mass_cont {a : ℝ} (ha : 0 ≤ a) (hb : 2*a < 1) :
    ContinuousOn (massTerm a) (Icc 0 (π/2)) := by
  have hi : ContinuousOn invL (Icc 0 (2*a)) := fun t ht =>
    (dinvL ht.1 (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
  have hh := hi.comp (f := fun t => 2*a*sin t) (by fun_prop)
    (show MapsTo _ (Icc 0 (π/2)) _ from fun t ht => z_bounds ha ht)
  exact (show ContinuousOn (fun t => a*sin t) (Icc 0 (π/2)) by fun_prop).mul
    (continuousOn_const.mul hh)

variable {a : ℝ} (ha : 0 < a) (hb : 2*a < 1)
include ha hb

theorem diagonal_term : 4*Phi a / a^2 = 16/π * ∫ t in (0:ℝ)..π/2, diag a t := by
  let H := fun t => 2*a*cos t * invL (2*a*sin t)
  have hπ : (0:ℝ) ≤ π/2 := by positivity
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (π/2)) :
      HasDerivAt H (4*a^2*diag a t - massTerm a t) t := by
    rw [uIcc_of_le hπ] at ht
    have he := z_bounds ha.le ht
    have hv := (dinvL he.1 (he.2.trans_lt hb)).comp t ((hasDerivAt_sin t).const_mul (2*a))
    convert ((hasDerivAt_cos t).const_mul (2*a)).mul hv using 1
    simp only [massTerm,diag,Function.comp_apply,R]
    ring
  have hc : ContinuousOn (diag a) (Icc 0 (π/2)) :=
    (show ContinuousOn (fun t => cos t^2) (Icc (0:ℝ) (π/2)) by fun_prop).mul
      ((contR hb).comp (f := fun t => 2*a*sin t) (by fun_prop) (fun _ h => z_bounds ha.le h))
  have hi : IntervalIntegrable (fun t => 4*a^2*diag a t) volume 0 (π/2) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hπ]; exact continuousOn_const.mul hc)
  have hh : IntervalIntegrable (massTerm a) volume 0 (π/2) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hπ]; exact mass_cont ha.le hb)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hh)
  rw [intervalIntegral.integral_sub hi hh, intervalIntegral.integral_const_mul] at he
  simp [H] at he
  change 4 * (1/π * ∫ t in (0:ℝ)..π/2, massTerm a t) / a^2 = _
  rw [← sub_eq_zero.mp he]
  field_simp
  ring

theorem reduction254 (x : ℝ) : original254 a x = G a x := by
  have hj := int_rect (cJ ha hb x)
  have hr := int_rect (crot ha hb x)
  have hd := int_density ha hb x
  have h₁ : (∫ p, J a x p ∂μ) = ∫ t in (0:ℝ)..π/2, diag a t := by
    rw [Fubini_t hj]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)]
    intro θ hθ
    exact J_radial ha hb x hθ
  have h₂ : (∫ p, J a x p ∂μ) = ∫ p, density a x p - rot a x p/2 ∂μ := by
    rw [Fubini_s hj,Fubini_s (F := fun p => density a x p - rot a x p/2) (hd.sub (hr.div_const 2))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    exact J_angular ha hb x hs
  rw [integral_sub hd (hr.div_const 2),integral_div] at h₂
  unfold original254 G
  rw [diagonal_term ha hb, ← h₁, h₂, ← Fubini_s hr]
  ring

end
end EulerianBilateral

/-! ## Parameter -/

/- The MRS coordinate in (224) covers all positive α. -/
namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 750000

theorem phi_cont {b : ℝ} (hb : 2*b < 1) : ContinuousOn Phi (Icc 0 b) := by
  have hk : IsCompact ((Icc 0 b) ×ˢ (Icc 0 (π/2))) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => massTerm p.1 p.2) ((Icc 0 b) ×ˢ (Icc 0 (π/2))) := by
    have hi : ContinuousOn invL (Icc 0 (2*b)) :=
      fun y h => (dinvL h.1 (h.2.trans_lt hb)).continuousAt.continuousWithinAt
    have he := hi.comp (f := fun p : ℝ × ℝ => 2*p.1*sin p.2) (by fun_prop)
      (s := ((Icc 0 b) ×ˢ (Icc 0 (π/2)))) (by
        intro p hp
        have hz := z_bounds hp.1.1 hp.2
        exact ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_left hp.1.2 (by norm_num))⟩)
    unfold massTerm
    exact (ContinuousOn.mul (by fun_prop) (continuousOn_const.mul he))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  have ht : (0:ℝ) ≤ π/2 := by positivity
  intro x hx
  refine continuousWithinAt_const.mul (intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := massTerm) (bound := fun _ => M) ?_ ?_ intervalIntegrable_const ?_)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [uIoc_of_le ht]
    exact ((mass_cont hy.1 ((mul_le_mul_of_nonneg_left hy.2 (by norm_num : (0:ℝ) ≤ 2)).trans_lt hb)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with y hy
    apply Eventually.of_forall
    intro t h
    rw [uIoc_of_le ht] at h
    exact hM (y,t) ⟨hy,Ioc_subset_Icc_self h⟩
  · apply Eventually.of_forall
    intro t h
    rw [uIoc_of_le ht] at h
    have ht' := Ioc_subset_Icc_self h
    exact (hc.comp (f := fun y => (y,t)) (s := Icc 0 b) (by fun_prop)
      (fun y hy => ⟨hy,ht'⟩)) x hx

@[simp] theorem phi_zero : Phi 0 = 0 := by simp [Phi]

theorem phi_inc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : 2*b < 1) :
    Phi a < Phi b := by
  have h0 := ha.trans hab.le
  have he : 2*a < 1 := by linarith
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 1/π)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (mass_cont ha he) (mass_cont h0 hb)
  · intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans (by linarith [pi_pos]))
    have ht' := Ioc_subset_Icc_self ht
    have hz := z_bounds ha ht'
    have hy := z_bounds h0 ht'
    exact mul_le_mul (mul_le_mul_of_nonneg_right hab.le hs)
      (mul_le_mul_of_nonneg_left (invL_mono hz.1 (hy.2.trans_lt hb)
        (mul_le_mul_of_nonneg_right (by linarith) hs)) (by norm_num))
      (mul_nonneg (by norm_num) (invL_nonneg hz.1 (hz.2.trans_lt he))) (by positivity)
  · refine ⟨π/2,⟨by positivity,le_rfl⟩,?_⟩
    simp only [massTerm,sin_pi_div_two,mul_one]
    have hp : 0 < invL (2*b) := by
      apply L_mono.lt_iff_lt.mp
      rw [Lzero, invL_right (by linarith) hb]; linarith
    have hle := invL_mono (by linarith : 0 ≤ 2*a) hb (by linarith)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (by positivity))

theorem inv_estimate {y : ℝ} (hy : 0 < y) (hb : y < 1) :
    y / (1-y) ≤ invL y := by
  let x := invL y
  have he : L x = y := invL_right hy.le hb
  have hx : 0 < x := L_mono.lt_iff_lt.mp (by rw [Lzero,he]; exact hy)
  have hs := sinh_pos_iff.mpr hx
  have hc : exp (-x) / sinh x ≤ 1 / (x*(x+1)) := by
    rw [exp_neg, ← one_div]
    field_simp [hs.ne',hx.ne', (exp_pos x).ne']
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm (exp x)]
    exact mul_le_mul (self_lt_sinh_iff.mpr hx).le (add_one_le_exp x) (by positivity) hs.le
  have hle : y ≤ x / (x+1) := by
    rw [← he, closedL hx.ne', show cosh x = sinh x + exp (-x) by linarith [cosh_sub_sinh x],
      add_div,div_self hs.ne']
    calc
      _ ≤ 1 + 1 / (x * (x+1)) - 1 / x := by linarith
      _ = _ := by field_simp; ring
  rw [div_le_iff₀ (sub_pos.mpr hb)]
  change y ≤ x * (1-y)
  rw [le_div_iff₀ (by positivity)] at hle
  nlinarith

end
end EulerianBilateral

/-! ## Profile -/

namespace EulerianBilateral
open Real Filter Topology Set MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

theorem endpoint_mass {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/2)
    {t : ℝ} (ht : t ∈ Icc (π/2-δ) (π/2)) :
    1 / (8*δ^2) ≤ massTerm ((1-δ^2)/2) t := by
  have hq : δ^2 ≤ 1/4 := by nlinarith
  have hv : 1-δ^2 ≤ sin t := by
    have he := one_sub_sq_div_two_le_cos (x := π/2-t)
    rw [cos_pi_div_two_sub] at he
    nlinarith [ht.1,ht.2]
  let z := 2*((1-δ^2)/2)*sin t
  have hz : 1-2*δ^2 ≤ z := by unfold z; nlinarith [mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-δ^2),sq_nonneg (δ^2)]
  have hp : 1/2 ≤ z := by linarith
  have hu : z < 1 := by
    unfold z
    exact (mul_le_of_le_one_right (by linarith) (sin_le_one _)).trans_lt (by nlinarith)
  have h0 : 0 < z := by linarith
  have hr : 1 / (8*δ^2) ≤ z * (z / (1-z)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1/4 ≤ z*z) (sq_nonneg δ)]
  refine (hr.trans (mul_le_mul_of_nonneg_left (inv_estimate h0 hu) h0.le)).trans_eq ?_
  unfold massTerm z
  ring

theorem phi_lower_bound {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/2) :
    1/(8*π*δ) ≤ Phi ((1-δ^2)/2) := by
  let a := (1-δ^2)/2
  have ha : 0 ≤ a := by unfold a; nlinarith
  have hb : 2*a < 1 := by unfold a; nlinarith
  have hπ : 0 ≤ π/2 - δ := by linarith [pi_gt_three]
  have hh : π/2-δ ≤ π/2 := by linarith
  have hi := (mass_cont ha hb).intervalIntegrable_of_Icc (by positivity : (0:ℝ) ≤ π/2)
    (μ := volume)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (π/2))] massTerm a := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have he := z_bounds ha (Ioc_subset_Icc_self ht)
    have hp := invL_nonneg he.1 (he.2.trans_lt hb)
    have hz := sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans (by linarith [pi_pos]))
    change 0 ≤ a*sin t * (2*invL (2*a*sin t))
    positivity
  have hsub := intervalIntegral.integral_mono_interval hπ hh le_rfl hnn hi
  have hsmall : IntervalIntegrable (massTerm a) volume (π/2-δ) (π/2) :=
    ((mass_cont ha hb).mono (Icc_subset_Icc hπ le_rfl)).intervalIntegrable_of_Icc hh
  have hl := intervalIntegral.integral_mono_on hh
    (intervalIntegrable_const (c := 1 / (8*δ^2))) hsmall (fun t ht => endpoint_mass hd hs ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl.trans hsub) (by positivity : 0 ≤ 1/π))
  apply le_of_eq
  field_simp
  ring

theorem parameter_exists {α : ℝ} (hα : 0 < α) :
    ∃! a : ℝ, 0 < a ∧ 2*a < 1 ∧ Phi a = α := by
  let δ := 1 / (2 + 8*π*α)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by
    have : 0 < 8*π*α := by positivity
    linarith)
  let b := (1-δ^2)/2
  have hb : 0 ≤ b := by unfold b; nlinarith
  have hu : 2*b < 1 := by unfold b; nlinarith
  have hαb : α ≤ Phi b := by
    apply le_trans _ (phi_lower_bound hd hs)
    rw [le_div_iff₀ (by positivity)]
    unfold δ
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb (phi_cont hu)
      (show α ∈ Icc (Phi 0) (Phi b) from ⟨by rw [phi_zero]; exact hα.le,hαb⟩)
  have h₀ : 0 < a := lt_of_le_of_ne ha.1 (by rintro rfl; rw [phi_zero] at he; linarith)
  have h₁ : 2*a < 1 := by linarith [ha.2]
  refine ⟨a,⟨h₀,h₁,he⟩,?_⟩
  rintro y ⟨hy,hy',he'⟩
  rcases lt_trichotomy y a with h | h | h
  · linarith [phi_inc hy.le h h₁]
  · exact h
  · linarith [phi_inc h₀.le h hy']

def amplitude {α : ℝ} (hα : 0 < α) : ℝ := (parameter_exists hα).exists.choose
theorem amplitude_spec {α : ℝ} (hα : 0 < α) :
    0 < amplitude hα ∧ 2*amplitude hα < 1 ∧ Phi (amplitude hα) = α :=
  (parameter_exists hα).exists.choose_spec

def profile {α : ℝ} (hα : 0 < α) := (amplitude hα)^2/4
theorem amplitude_eq {α : ℝ} (hα : 0 < α) : amplitude hα = 2*√(profile hα) := by
  rw [profile,sqrt_div (sq_nonneg _),sqrt_sq (amplitude_spec hα).1.le]
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  ring

end
end EulerianBilateral

/-! ## Multiplier -/

/- The Fourier side and the bond side are actual Hilbert spaces.
   All multipliers in this file act on the normalized Haar L² space. -/
namespace EulerianBilateral
open Real Set MeasureTheory AddCircle
noncomputable section
set_option maxHeartbeats 900000
abbrev ν := @haarAddCircle 1 inferInstance
abbrev Wave := ↥(Lp ℂ 2 ν)
abbrev Bonds := ↥(lp (fun _ : ℤ => ℂ) 2)
abbrev Modes := C(Torus, ℂ)
def basis : Wave ≃L[ℂ] Bonds := (@fourierBasis 1 _).repr.toContinuousLinearEquiv

theorem mult_mem (F : Modes) (g : Wave) : MemLp (fun t => F t * g t) 2 ν := by
  apply MemLp.of_le_mul (c := ‖F‖) (Lp.memLp g)
  · exact F.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · exact Filter.Eventually.of_forall fun t => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _))

def act (F : Modes) (g : Wave) : Wave := (mult_mem F g).toLp _
theorem ae_act (F : Modes) (g : Wave) :
    ∀ᵐ t ∂ν, act F g t = F t * g t := (mult_mem F g).coeFn_toLp

def mult (F : Modes) : Wave →L[ℂ] Wave :=
  LinearMap.mkContinuous
    ({ toFun := act F
       map_add' := by
         intro g h
         apply Lp.ext
         filter_upwards [ae_act F (g+h), Lp.coeFn_add g h, Lp.coeFn_add (act F g) (act F h),
           ae_act F g, ae_act F h] with t h₁ h₂ h₃ h₄ h₅
         simp only [h₁,h₂,h₃, Pi.add_apply, h₄,h₅, mul_add]
       map_smul' := by
         intro c g
         change act F (c • g) = c • act F g
         apply Lp.ext
         filter_upwards [ae_act F (c • g), Lp.coeFn_smul c g, Lp.coeFn_smul c (act F g),
           ae_act F g] with t h₁ h₂ h₃ h₄
         simp only [h₁,h₂,h₃,Pi.smul_apply,h₄,smul_eq_mul]; ring } : Wave →ₗ[ℂ] Wave)
    ‖F‖ (by
      intro g
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      change ∀ᵐ t ∂ν, ‖act F g t‖ ≤ ‖F‖ * ‖g t‖
      filter_upwards [ae_act F g] with t h
      rw [h,norm_mul]
      exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _))

theorem ae_mult (F : Modes) (g : Wave) :
    ∀ᵐ t ∂ν, mult F g t = F t * g t := ae_act F g

theorem mult_pair {F H : Modes} (h : ∀ t, F t * H t = 1) : mult F * mult H = 1 := by
  apply ContinuousLinearMap.ext
  intro g
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply]
  apply Lp.ext
  filter_upwards [ae_mult F (mult H g), ae_mult H g] with t h₁ h₂
  rw [h₁,h₂,← mul_assoc,h,one_mul]

theorem unit_nonzero {F : Modes} (hf : ∀ t, F t ≠ 0) : IsUnit (mult F) := by
  let H : Modes := ⟨fun t => (F t)⁻¹, F.continuous.inv₀ hf⟩
  exact ⟨⟨mult F,mult H,mult_pair (fun t => mul_inv_cancel₀ (hf t)),
     mult_pair (fun t => inv_mul_cancel₀ (hf t))⟩,rfl⟩

theorem singular {F : Modes} {t : Torus} (h : F t = 0) : ¬ IsUnit (mult F) := by
  rintro ⟨u, hu⟩
  let B : Wave →L[ℂ] Wave := ↑u⁻¹
  have hB : B * mult F = 1 := by rw [← hu]; exact u.inv_mul
  let δ := 1 / (‖B‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let b : Modes := ⟨fun y => ((max (δ - ‖F y‖) 0 : ℝ) : ℂ), by fun_prop⟩
  let g := ContinuousMap.toLp 2 ν ℂ b
  have hg : g ≠ 0 := by
    intro hz
    have hb : b = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν
      (hz.trans (map_zero _).symm)
    have hbt : b t = 0 := by rw [hb]; rfl
    simp [b,h,max_eq_left hd.le,hd.ne'] at hbt
  have hh : ‖mult F g‖ ≤ δ * ‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_mult F g, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν b] with y he hb
    rw [he,norm_mul]
    by_cases hy : ‖F y‖ ≤ δ
    · exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    · have hz : g y = b y := hb
      simp [hz,b,max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))]
  have hk : ‖B‖ * δ < 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    linarith
  have he : B (mult F g) = g := by
    rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply]
  have hf := (B.le_opNorm (mult F g)).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [he, ← mul_assoc] at hf
  exact (not_lt_of_ge hf) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hg) hk)

theorem spectrum_mult (F : Modes) : spectrum ℂ (mult F) = Set.range F := by
  ext z
  let H : Modes := ⟨fun y => z - F y, by fun_prop⟩
  have he : algebraMap ℂ (Wave →L[ℂ] Wave) z - mult F = mult H := by
    apply ContinuousLinearMap.ext
    intro g
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.algebraMap_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (z • g) (mult F g), Lp.coeFn_smul z g, ae_mult F g,
      ae_mult H g] with t h₁ h₂ h₃ h₄
    simp only [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]
    exact (sub_mul z (F t) (g t)).symm
  rw [spectrum.mem_iff,he]
  constructor
  · intro hu
    by_contra h
    exact hu (unit_nonzero fun t ht => h ⟨t, (sub_eq_zero.mp ht).symm⟩)
  · rintro ⟨t,rfl⟩
    exact singular (t := t) (sub_self _)

end
end EulerianBilateral

/-! ## Bonds -/

namespace EulerianBilateral
open Real Set MeasureTheory AddCircle
noncomputable section
set_option maxHeartbeats 700000

def transfer : (Wave →L[ℂ] Wave) ≃ₐ[ℂ] (Bonds →L[ℂ] Bonds) where
  __ := (basis.arrowCongr basis).toLinearEquiv
  map_mul' := by
    intro A B
    apply ContinuousLinearMap.ext
    intro v
    change basis (A (B (basis.symm v))) =
      basis (A (basis.symm (basis (B (basis.symm v)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  commutes' := by
    intro z
    apply ContinuousLinearMap.ext
    intro v
    change basis ((algebraMap ℂ (Wave →L[ℂ] Wave) z) (basis.symm v)) = _
    rw [ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.algebraMap_apply,
      map_smul, ContinuousLinearEquiv.apply_symm_apply]

def laurent (F : Modes) : Bonds →L[ℂ] Bonds := transfer (mult F)
def vacuum : Bonds := lp.single 2 0 (1:ℂ)
theorem spectrum_laurent (F : Modes) : spectrum ℂ (laurent F) = Set.range F :=
  (AlgEquiv.spectrum_eq transfer (mult F)).trans (spectrum_mult F)

theorem matrix_entry (F : Modes) (k : ℤ) :
    laurent F vacuum k = fourierCoeff F k := by
  have hv : basis.symm vacuum = (@fourierBasis 1 _) 0 :=
    (@fourierBasis 1 _).repr_symm_single 0
  have h0 : ∀ᵐ t ∂ν, basis.symm vacuum t = 1 := by
    rw [hv, coe_fourierBasis]
    filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t h
    rw [h, fourier_zero]
  have he : mult F (basis.symm vacuum) = ContinuousMap.toLp 2 ν ℂ F := by
    apply Lp.ext
    filter_upwards [ae_mult F (basis.symm vacuum), h0,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν F] with t h₁ h₂ h₃
    rw [h₁,h₂,h₃,mul_one]
  change basis (mult F (basis.symm vacuum)) k = _
  rw [he]
  exact (fourierBasis_repr _ k).trans (fourierCoeff_toLp F k)

def curve (a x : ℝ) : ℂ := G a x

variable {a : ℝ} (ha : 0 < a) (hb : 2*a < 1)
include ha hb
theorem dc (x : ℝ) : HasDerivAt (curve a) (↑(GD a x)) x :=
  ((regular_G ha hb).1 x).ofReal_comp
theorem cc : Continuous (curve a) := continuous_iff_continuousAt.mpr fun x =>
  (dc ha hb x).continuousAt

omit ha hb in
theorem curve_turn (a : ℝ) : curve a 0 = curve a 1 := congrArg Complex.ofReal (ends_G a).1

def symbol (ha : 0 < a) (hb : 2*a < 1) : Modes :=
  periodize (curve a) (cc ha hb) (curve_turn a)

def frozen (ha : 0 < a) (hb : 2*a < 1) := laurent (symbol ha hb)

theorem summable_symbol : Summable (fourierCoeff (symbol ha hb)) :=
  summable_coeff (cc ha hb) (curve_turn a) (g := fun x => ↑(GD a x))
    (dc ha hb) (Complex.continuous_ofReal.comp (regular_G ha hb).2)
    (congrArg Complex.ofReal (ends_G a).2)

theorem symbol_at {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    symbol ha hb (↑x) = ↑(G a x) :=
  liftIco_coe_apply (p := (1:ℝ)) (a := 0) (f := curve a) (by simpa using hx)

theorem symbol_range :
    Set.range (symbol ha hb) = Complex.ofReal '' Icc (G a (1/2)) (G a 0) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨G a (equivIco (1:ℝ) 0 x), G_order ha hb _, rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have hc : Continuous (G a) := continuous_iff_continuousAt.mpr fun x =>
      ((regular_G ha hb).1 x).continuousAt
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
      hc.continuousOn hy
    refine ⟨(↑x), ?_⟩
    rw [symbol_at ha hb ⟨hx.1,hx.2.trans_lt (by norm_num)⟩, he]

theorem frozen_spectrum :
    spectrum ℂ (frozen ha hb) = Complex.ofReal '' Icc (G a (1/2)) (G a 0) :=
  (spectrum_laurent _).trans (symbol_range ha hb)

omit ha hb in
theorem mirror (a x : ℝ) : G a (1-x) = G a x := by
  simp only [G, density, arg, rad, mul_sub, mul_one, cos_pi_sub, neg_sq]

omit ha hb in
theorem flip (k : ℤ) (x : ℝ) :
    fourier k (↑(1-x) : Torus) = fourier (-k) (↑x : Torus) := by
  rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub,fourier_apply,fourier_apply,
    zsmul_neg,neg_zsmul]

theorem coeff_integral (k : ℤ) :
    fourierCoeff (symbol ha hb) k =
      ∫ x in (0:ℝ)..1, fourier (-k) (↑x : Torus) * curve a x := by
  unfold symbol
  rw [periodize_coeff, fourierCoeffOn_eq_integral]
  simp [smul_eq_mul]

theorem coeff_even (k : ℤ) :
    fourierCoeff (symbol ha hb) (-k) = fourierCoeff (symbol ha hb) k := by
  rw [coeff_integral, coeff_integral]
  have ht := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x => fourier (-k) (↑x : Torus) * curve a x) 1
  simp only [sub_self, sub_zero] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [flip, curve, mirror]

theorem coeff_real (k : ℤ) :
    (starRingEnd ℂ) (fourierCoeff (symbol ha hb) k) = fourierCoeff (symbol ha hb) k := by
  calc
    _ = fourierCoeff (symbol ha hb) (-k) := by
      rw [coeff_integral, coeff_integral, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
      simp only [map_mul, ← fourier_neg, curve, Complex.conj_ofReal]
    _ = _ := coeff_even ha hb k

theorem column_identification (k : ℤ) :
    (column (symbol ha hb) k : ℂ) = frozen ha hb vacuum k := by
  unfold column frozen
  rw [matrix_entry, coeff_even, ← Complex.conj_eq_iff_re]
  exact coeff_real ha hb k
end
end EulerianBilateral

/-! ## Equations -/

/- Proposition 6R.7. The two sides are constructed independently.
   Start with the angular representation (254) and the scalar energy laws
   (295) and (296). Take the infimum and supremum of the actual spectrum. -/
namespace EulerianBilateral
open Real Set MeasureTheory AddCircle
noncomputable section
set_option maxHeartbeats 650000

variable {α : ℝ} (hα : 0 < α)
def coeffs := column (symbol (amplitude_spec hα).1 (amplitude_spec hα).2.1)
def AFr := frozen (amplitude_spec hα).1 (amplitude_spec hα).2.1
def realSpec := {x : ℝ | (x:ℂ) ∈ spectrum ℂ (AFr hα)}
def kMinus := sInf (realSpec hα)
def kPlus := sSup (realSpec hα)

theorem input254 (t : Torus) :
    symbol (amplitude_spec hα).1 (amplitude_spec hα).2.1 t =
      ↑(original254 (amplitude hα) (equivIco (1:ℝ) 0 t)) := by
  rw [reduction254 (amplitude_spec hα).1 (amplitude_spec hα).2.1]
  rfl

theorem entry (k : ℤ) : (coeffs hα k : ℂ) = AFr hα vacuum k :=
  column_identification _ _ k

theorem spec_eq : realSpec hα =
    Icc (G (amplitude hα) (1/2)) (G (amplitude hα) 0) := by
  ext x
  simp [realSpec, AFr, frozen_spectrum]

theorem endpoints :
    kMinus hα = G (amplitude hα) (1/2) ∧ kPlus hα = G (amplitude hα) 0 := by
  have h := (G_order (amplitude_spec hα).1 (amplitude_spec hα).2.1 0).1
  rw [kMinus,kPlus,spec_eq]
  exact ⟨csInf_Icc h,csSup_Icc h⟩

theorem summable_column : Summable (fun k => |coeffs hα k|) :=
  column_summable (summable_symbol _ _)

theorem frequency_sums :
    HasSum (fun k => parity k * coeffs hα k) (kMinus hα) ∧
    HasSum (coeffs hα) (kPlus hα) := by
  have h := recon (summable_symbol (amplitude_spec hα).1 (amplitude_spec hα).2.1)
  rw [symbol_at _ _ (by norm_num : (1/2:ℝ) ∈ Ico 0 1),
    symbol_at _ _ (by norm_num : (0:ℝ) ∈ Ico 0 1), Complex.ofReal_re,Complex.ofReal_re] at h
  rw [(endpoints hα).1,(endpoints hα).2]
  exact h

theorem absolute_pairs :
    Summable (fun p : ℤ × ℤ => |coeffs hα p.1 * cubic p.1 p.2|) ∧
    Summable (fun p : ℤ × ℤ => |parity p.1 * coeffs hα p.1 * cubic p.1 p.2|) := by
  refine ⟨absolute _ (summable_column hα) cubic_abs, absolute (fun k => parity k * coeffs hα k)
    ?_ cubic_abs⟩
  apply (summable_column hα).congr
  intro k
  rcases sign_cases k with h | h <;> simp [h]

/-- M15 (297). The only premise is positivity of the parameter. -/
theorem eq297 :
    (kMinus hα = (32/π) * ∫ θ in (0:ℝ)..π/2, 1/(1 - W (uTheta (amplitude hα) θ))) ∧
    (kMinus hα = ∑' k : ℤ, parity k * coeffs hα k) ∧
    (kMinus hα = 32/π^3 * ∑' m : ℤ, ∑' k : ℤ,
      coeffs hα k * (1 / (1+2*(k:ℝ)-4*(m:ℝ))^3)) := by
  have h := (frequency_sums hα).1.tsum_eq.symm
  exact ⟨(endpoints hα).1.trans (lower_energy (amplitude_spec hα).1 (amplitude_spec hα).2.1),
    h, h.trans (lower _ (summable_column hα) cubic_abs cubic_value)⟩

/-- M15 (298). The only premise is positivity of the parameter. -/
theorem eq298 :
    (kPlus hα = (16/π) * ∫ θ in (0:ℝ)..π/2, 1/V (uTheta (amplitude hα) θ)) ∧
    (kPlus hα = ∑' k : ℤ, coeffs hα k) ∧
    (kPlus hα = 32/π^3 * ∑' m : ℤ, ∑' k : ℤ,
      parity k * coeffs hα k * (1 / (1+2*(k:ℝ)-4*(m:ℝ))^3)) := by
  have h := (frequency_sums hα).2.tsum_eq.symm
  exact ⟨(endpoints hα).2.trans (upper_energy (amplitude_spec hα).1 (amplitude_spec hα).2.1),
    h, h.trans (upper _ (summable_column hα) cubic_abs cubic_value)⟩

end
end EulerianBilateral

/-! ## Checks -/

/- Additional checks against totalized division, integrals, and series. -/
namespace EulerianBilateral
open Real Set MeasureTheory AddCircle
noncomputable section
set_option maxHeartbeats 600000

theorem cubic_ne (k m : ℤ) : (1+2*(k:ℝ)-4*(m:ℝ)) ≠ 0 := by
  exact_mod_cast (show 1+2*k-4*m ≠ (0:ℤ) by omega)

theorem W_denom {y : ℝ} (hy : 0 ≤ y) (hu : y < 1) :
    0 < 1 - W (invL y) := by
  by_cases he : y = 0
  · norm_num [he,W]
  have hi : 0 < invL y := L_mono.lt_iff_lt.mp
    (by rw [Lzero,invL_right hy hu]; exact lt_of_le_of_ne hy (Ne.symm he))
  rw [W, if_neg hi.ne',invL_right hy hu,sub_sub_cancel]
  exact div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hy (Ne.symm he))) hi

theorem G_floor {a : ℝ} (ha : 0 < a) (hb : 2*a < 1) (x : ℝ) : 24 ≤ G a x := by
  have hi := int_rect (F := fun _ => 3) continuousOn_const
  have he : ∀ᵐ p ∂μ, p ∈ rect := ae_restrict_mem rect_meas
  have h : (∫ _p, (3:ℝ) ∂μ) ≤ ∫ p, density a x p ∂μ := by
    apply integral_mono_ae hi (int_density ha hb x)
    filter_upwards [he] with p hp
    have hr := arg_range ha x (rect_sub hp)
    exact Rzero ▸ R_order le_rfl (hr.2.trans_lt hb) hr.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 16/π))
  rw [Fubini_t hi]
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]
  apply le_of_eq
  field_simp
  ring

variable {α : ℝ} (hα : 0 < α)

theorem lower_integrable : IntervalIntegrable
    (fun θ => 1/(1-W (uTheta (amplitude hα) θ))) volume 0 (π/2) := by
  by_contra h
  have h₀ := G_floor (amplitude_spec hα).1 (amplitude_spec hα).2.1 (1/2)
  rw [lower_energy (amplitude_spec hα).1 (amplitude_spec hα).2.1,
    intervalIntegral.integral_undef h] at h₀
  norm_num at h₀

theorem upper_integrable : IntervalIntegrable
    (fun θ => 1/V (uTheta (amplitude hα) θ)) volume 0 (π/2) := by
  by_contra h
  have h₀ := G_floor (amplitude_spec hα).1 (amplitude_spec hα).2.1 0
  rw [upper_energy (amplitude_spec hα).1 (amplitude_spec hα).2.1,
    intervalIntegral.integral_undef h] at h₀
  norm_num at h₀

def symbol254 : Modes where
  toFun t := ↑(original254 (amplitude hα) (equivIco (1:ℝ) 0 t))
  continuous_toFun := (symbol (amplitude_spec hα).1 (amplitude_spec hα).2.1).continuous.congr
    (input254 hα)

theorem operator254 : AFr hα = laurent (symbol254 hα) :=
  congrArg laurent (ContinuousMap.ext (input254 hα))

theorem spectrum254 :
    spectrum ℂ (laurent (symbol254 hα)) = Complex.ofReal '' Icc (kMinus hα) (kPlus hα) := by
  rw [← operator254, (endpoints hα).1,(endpoints hα).2]
  exact frozen_spectrum _ _

theorem entry254 (k : ℤ) : (coeffs hα k : ℂ) = laurent (symbol254 hα) vacuum k := by
  rw [← operator254, entry]

end
end EulerianBilateral
