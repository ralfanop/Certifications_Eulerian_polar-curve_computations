import Mathlib

/- M15 v4, Proposition 15.16 (1474), analytic implication, pages 325–326.
   15.tex SHA-256 8be5e698ac3ab7d17e134b993047950b11daf097c2c7d60f0762ab56b07d4a05 -/
set_option maxHeartbeats 1500000

/-!
# Integrating factor for the scalar linear equation in Proposition 15.16

For continuous real a and f, solve u' + a u = f on the real line subject
to u(0) = u(T). The lower bound on a is only needed on the closed interval.
Neither endpoint compatibility of f nor periodicity of a is required for
the norm estimate on this interval. Periodicity of both inputs gives a
globally periodic solution by uniqueness for the initial value problem.
-/

noncomputable section
namespace Manuscript15.ReviewV4.Inverse
open MeasureTheory

/-- The positive integrating factor normalized at the left endpoint. -/
def factor (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0:ℝ)..t, a s)

/-- Primitive of the forcing term multiplied by the integrating factor. -/
def weighted (a f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, factor a s * f s

/-- The value at zero determined by equality of the two endpoint values. -/
def initial (T : ℝ) (a f : ℝ → ℝ) : ℝ :=
  weighted a f T / (factor a T - 1)

/-- The inverse evaluated at one forcing term. Its specification is below. -/
def solve (T : ℝ) (a f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (weighted a f t + initial T a f) / factor a t

theorem factor_zero (a : ℝ → ℝ) : factor a 0 = 1 := by
  simp [factor]

theorem factor_pos (a : ℝ → ℝ) (t : ℝ) : 0 < factor a t :=
  Real.exp_pos _

theorem factor_deriv (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (factor a) (factor a t * a t) t :=
  (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).exp

theorem factor_continuous (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (factor a) :=
  continuous_iff_continuousAt.mpr fun t => (factor_deriv a ha t).continuousAt

theorem factor_gt_one (T n : ℝ) (a : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t) :
    1 < factor a T := by
  apply Real.one_lt_exp_iff.mpr
  have hc : Continuous (fun _ : ℝ => n) := continuous_const
  have hi : (∫ _ in (0:ℝ)..T, n) ≤ ∫ s in (0:ℝ)..T, a s :=
    intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable 0 T)
      (ha.intervalIntegrable 0 T) hl
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  exact (mul_pos hT hn).trans_le hi

theorem weighted_deriv (a f : ℝ → ℝ) (ha : Continuous a) (hf : Continuous f)
    (t : ℝ) : HasDerivAt (weighted a f) (factor a t * f t) t := by
  have hc : Continuous (fun s => factor a s * f s) := (factor_continuous a ha).mul hf
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem solve_zero (T : ℝ) (a f : ℝ → ℝ) : solve T a f 0 = initial T a f := by
  simp [solve, weighted, factor_zero]

theorem solve_endpoints (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t) :
    solve T a f 0 = solve T a f T := by
  have hne := (sub_pos.mpr (factor_gt_one T n a hT hn ha hl)).ne'
  have hz : initial T a f * (factor a T - 1) = weighted a f T :=
    div_mul_cancel₀ _ hne
  rw [solve_zero, solve, eq_div_iff (factor_pos a T).ne']
  linarith only [hz]

theorem solve_deriv (T : ℝ) (a f : ℝ → ℝ) (ha : Continuous a) (hf : Continuous f)
    (t : ℝ) : HasDerivAt (solve T a f) (f t - a t * solve T a f t) t := by
  have hE := (factor_pos a t).ne'
  have hd := ((weighted_deriv a f ha hf t).add_const (initial T a f)).div
    (factor_deriv a ha t) hE
  have he : f t - a t * solve T a f t =
      (factor a t * f t * factor a t -
        (weighted a f t + initial T a f) * (factor a t * a t)) / factor a t ^ 2 := by
    unfold solve
    field_simp
    <;> ring
  rw [he]
  exact hd

theorem solve_spec (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t) :
    Continuous (solve T a f) ∧ solve T a f 0 = solve T a f T ∧
    ∀ t : ℝ, HasDerivAt (solve T a f) (f t - a t * solve T a f t) t :=
  ⟨continuous_iff_continuousAt.mpr fun t => (solve_deriv T a f ha hf t).continuousAt,
    solve_endpoints T n a f hT hn ha hl, solve_deriv T a f ha hf⟩

/-- The integrating-factor identity for any classical solution, for
both signs of the terminal time and without an endpoint condition. -/
theorem variation (a f : ℝ → ℝ) (ha : Continuous a) (hf : Continuous f)
    (u : ℝ → ℝ) (hd : ∀ t : ℝ, HasDerivAt u (f t - a t * u t) t) (t : ℝ) :
    weighted a f t = factor a t * u t - u 0 := by
  have hc : Continuous (fun s => factor a s * f s) := (factor_continuous a ha).mul hf
  have hp (s : ℝ) : HasDerivAt (fun r => factor a r * u r) (factor a s * f s) s := by
    rw [show factor a s * f s = factor a s * a s * u s +
      factor a s * (f s - a s * u s) by ring]
    exact (factor_deriv a ha s).mul (hd s)
  have h : (∫ s in (0:ℝ)..t, factor a s * f s) =
      factor a t * u t - factor a 0 * u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => factor a s * u s)
      (f' := fun s => factor a s * f s) (fun s _ => hp s) (hc.intervalIntegrable 0 t)
  rw [factor_zero, one_mul] at h
  exact h

theorem solve_eq (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (u : ℝ → ℝ) (he : u 0 = u T)
    (hd : ∀ t : ℝ, HasDerivAt u (f t - a t * u t) t) :
    solve T a f = u := by
  have hne := (sub_pos.mpr (factor_gt_one T n a hT hn ha hl)).ne'
  have h0 : initial T a f = u 0 := by
    rw [initial, div_eq_iff hne, variation a f ha hf u hd T, ← he]
    ring
  funext t
  rw [solve, div_eq_iff (factor_pos a t).ne', h0, variation a f ha hf u hd t]
  ring

theorem existsUnique (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t) :
    ∃! u : ℝ → ℝ, Continuous u ∧ u 0 = u T ∧
      ∀ t : ℝ, HasDerivAt u (f t - a t * u t) t := by
  refine ⟨solve T a f, solve_spec T n a f hT hn ha hf hl, ?_⟩
  intro u hu
  exact (solve_eq T n a f hT hn ha hf hl u hu.2.1 hu.2.2).symm

/-- The integrating factor times the excess over M/n is nonincreasing.
The endpoint condition rules out a positive initial excess. -/
theorem upper_of_solution (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (u : ℝ → ℝ) (he : u 0 = u T)
    (hd : ∀ t : ℝ, HasDerivAt u (f t - a t * u t) t)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc 0 T, f t ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : u t ≤ M/n := by
  let w := fun s => factor a s * (u s - M/n)
  have dw (s : ℝ) : HasDerivAt w (factor a s * (f s - a s * (M/n))) s := by
    rw [show factor a s * (f s - a s * (M/n)) =
      factor a s * a s * (u s - M/n) + factor a s * (f s - a s * u s) by ring]
    exact (factor_deriv a ha s).mul ((hd s).sub_const (M/n))
  have diff : Differentiable ℝ w := fun s => (dw s).differentiableAt
  have anti : AntitoneOn w (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) diff.continuous.continuousOn
      diff.differentiableOn ?_
    intro s hs
    have hs' : s ∈ Set.Icc 0 T := interior_subset hs
    rw [(dw s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (factor_pos a s).le
    apply sub_nonpos.mpr
    calc
      f s ≤ M := hb s hs'
      _ = n * (M/n) := (mul_div_cancel₀ M hn.ne').symm
      _ ≤ a s * (M/n) := mul_le_mul_of_nonneg_right (hl s hs') (div_nonneg hM hn.le)
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hEnd := anti h0 (show T ∈ Set.Icc 0 T from ⟨hT.le, le_rfl⟩) hT.le
  have hNow := anti h0 ht ht.1
  dsimp only [w] at hEnd hNow
  rw [factor_zero, one_mul, ← he] at hEnd
  rw [factor_zero, one_mul] at hNow
  have hStart : u 0 ≤ M/n := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr (factor_gt_one T n a hT hn ha hl)) (sub_pos.mpr h)
    linarith only [hp, hEnd]
  by_contra! h
  exact (not_lt_of_ge (hNow.trans (sub_nonpos.mpr hStart)))
    (mul_pos (factor_pos a t) (sub_pos.mpr h))

/-- Two-sided estimate for any solution. This also applies to differences
of solutions without first identifying them with the explicit formula. -/
theorem bound_of_solution (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (u : ℝ → ℝ) (he : u 0 = u T)
    (hd : ∀ t : ℝ, HasDerivAt u (f t - a t * u t) t)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : |u t| ≤ M/n := by
  refine abs_le.mpr ⟨?_, upper_of_solution T n a f hT hn ha hl u he hd M hM
    (fun s hs => (abs_le.mp (hb s hs)).2) t ht⟩
  have dn (s : ℝ) : HasDerivAt (fun x => -u x) (-f s - a s * (-u s)) s := by
    rw [show -f s - a s * (-u s) = -(f s - a s * u s) by ring]
    exact (hd s).neg
  have hneg : ∀ s ∈ Set.Icc 0 T, -f s ≤ M :=
    fun s hs => (neg_le_abs _).trans (hb s hs)
  have hu : -u t ≤ M/n := upper_of_solution T n a (fun x => -f x) hT hn ha hl
    (fun x => -u x) (congrArg Neg.neg he) dn M hM hneg t ht
  linarith only [hu]

theorem bound (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) : |solve T a f t| ≤ M/n :=
  bound_of_solution T n a f hT hn ha hl (solve T a f)
    (solve_endpoints T n a f hT hn ha hl) (solve_deriv T a f ha hf) M hM hb t ht

/-- The estimate also controls changes of forcing with fixed coefficient. -/
theorem bound_sub (T n : ℝ) (a f g : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc 0 T, |f t - g t| ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    |solve T a f t - solve T a g t| ≤ M/n := by
  let u := fun s => solve T a f s - solve T a g s
  have he : u 0 = u T := by
    dsimp only [u]
    rw [solve_endpoints T n a f hT hn ha hl, solve_endpoints T n a g hT hn ha hl]
  have hd (s : ℝ) : HasDerivAt u (f s - g s - a s * u s) s := by
    rw [show f s - g s - a s * u s =
      (f s - a s * solve T a f s) - (g s - a s * solve T a g s) by dsimp only [u]; ring]
    exact (solve_deriv T a f ha hf s).sub (solve_deriv T a g ha hg s)
  exact bound_of_solution T n a (fun s => f s - g s) hT hn ha hl u he hd M hM hb t ht

/-- Global periodicity follows when both input functions repeat. -/
theorem solve_periodic (T n : ℝ) (a f : ℝ → ℝ) (hT : 0 < T) (hn : 0 < n)
    (ha : Continuous a) (hf : Continuous f) (hl : ∀ t ∈ Set.Icc 0 T, n ≤ a t)
    (pa : Function.Periodic a T) (pf : Function.Periodic f T) :
    Function.Periodic (solve T a f) T := by
  let u := solve T a f
  let v := fun t => u (t + T)
  have du (s : ℝ) : HasDerivAt u (f s - a s * u s) s := solve_deriv T a f ha hf s
  have dv (s : ℝ) : HasDerivAt v (f s - a s * v s) s := by
    have hs : HasDerivAt (fun r : ℝ => r+T) 1 s := (hasDerivAt_id' s).add_const T
    have hd := (du (s+T)).comp s hs
    rw [mul_one, pf s, pa s] at hd
    exact hd
  have h0 : v 0 = u 0 := by
    dsimp only [v]
    rw [zero_add]
    exact (solve_endpoints T n a f hT hn ha hl).symm
  intro t
  have hv := variation a f ha hf v dv t
  rw [h0] at hv
  have hu := variation a f ha hf u du t
  change v t = u t
  apply mul_left_cancel₀ (factor_pos a t).ne'
  linarith only [hv, hu]

end Manuscript15.ReviewV4.Inverse
end

#print axioms Manuscript15.ReviewV4.Inverse.factor_deriv
#print axioms Manuscript15.ReviewV4.Inverse.factor_gt_one
#print axioms Manuscript15.ReviewV4.Inverse.weighted_deriv
#print axioms Manuscript15.ReviewV4.Inverse.solve_spec
#print axioms Manuscript15.ReviewV4.Inverse.variation
#print axioms Manuscript15.ReviewV4.Inverse.solve_eq
#print axioms Manuscript15.ReviewV4.Inverse.existsUnique
#print axioms Manuscript15.ReviewV4.Inverse.upper_of_solution
#print axioms Manuscript15.ReviewV4.Inverse.bound_of_solution
#print axioms Manuscript15.ReviewV4.Inverse.bound
#print axioms Manuscript15.ReviewV4.Inverse.bound_sub
#print axioms Manuscript15.ReviewV4.Inverse.solve_periodic
#print axioms Manuscript15.ReviewV4.Inverse.factor_zero
#print axioms Manuscript15.ReviewV4.Inverse.factor_pos
#print axioms Manuscript15.ReviewV4.Inverse.factor_continuous
#print axioms Manuscript15.ReviewV4.Inverse.solve_zero
#print axioms Manuscript15.ReviewV4.Inverse.solve_endpoints
#print axioms Manuscript15.ReviewV4.Inverse.solve_deriv

noncomputable section
namespace Manuscript15.ReviewV4.Inverse
open Set

/-- A periodic inverse on one period, with a uniform operator bound.
We use the full space of continuous forcings. Its elements need not have
matching endpoint values. The output always has matching values. -/
theorem periodicOperator (T n : ℝ) (a : ℝ → ℝ)
    (hT : 0 < T) (hn : 0 < n) (ha : Continuous a)
    (hl : ∀ t ∈ Icc 0 T, n ≤ a t) :
    ∃ L : C(Icc (0:ℝ) T, ℝ) →L[ℝ] C(Icc (0:ℝ) T, ℝ),
    ‖L‖ ≤ 1/n ∧ ∀ f : C(Icc (0:ℝ) T, ℝ),
      ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = u T ∧
      (∀ t : Icc (0:ℝ) T, (L f) t = u t) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivAt u (f t - a t * u t) t := by
  let extF := fun (f : C(Icc (0:ℝ) T, ℝ)) (t : ℝ) => f (projIcc 0 T hT.le t)
  have cF (f : C(Icc (0:ℝ) T, ℝ)) : Continuous (extF f) :=
    f.continuous.comp continuous_projIcc
  let y := fun (f : C(Icc (0:ℝ) T, ℝ)) => solve T a (extF f)
  have spec (f : C(Icc (0:ℝ) T, ℝ)) :
      Continuous (y f) ∧ y f 0 = y f T ∧
      ∀ t : ℝ, HasDerivAt (y f) (extF f t - a t * y f t) t :=
    solve_spec T n a (extF f) hT hn ha (cF f) hl
  have hsum (f g : C(Icc (0:ℝ) T, ℝ)) : y (f + g) = fun t => y f t + y g t := by
    apply solve_eq T n a (extF (f+g)) hT hn ha (cF _) hl
    · exact congrArg₂ (· + ·) (spec f).2.1 (spec g).2.1
    · intro t
      have hd := ((spec f).2.2 t).add ((spec g).2.2 t)
      change HasDerivAt _ ((extF f t + extF g t) - a t * (y f t + y g t)) t
      rw [show extF f t + extF g t - a t * (y f t + y g t) =
        (extF f t - a t * y f t) + (extF g t - a t * y g t) by ring]
      exact hd
  have hscale (c : ℝ) (f : C(Icc (0:ℝ) T, ℝ)) :
      y (c • f) = fun t => c * y f t := by
    apply solve_eq T n a (extF (c • f)) hT hn ha (cF _) hl
    · exact congrArg (c * ·) (spec f).2.1
    · intro t
      change HasDerivAt _ (c * extF f t - a t * (c * y f t)) t
      rw [show c * extF f t - a t * (c * y f t) = c*(extF f t - a t * y f t) by ring]
      exact ((spec f).2.2 t).const_mul c
  let A : C(Icc (0:ℝ) T, ℝ) →ₗ[ℝ] C(Icc (0:ℝ) T, ℝ) :=
    { toFun := fun f => ⟨fun t => y f t, (spec f).1.comp continuous_subtype_val⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        exact congrFun (hsum f g) t
      map_smul' := by
        intro c f
        apply ContinuousMap.ext
        intro t
        exact congrFun (hscale c f) t }
  have hbound (f : C(Icc (0:ℝ) T, ℝ)) : ‖A f‖ ≤ 1/n * ‖f‖ := by
    rw [show 1/n * ‖f‖ = ‖f‖/n by ring]
    apply ((A f).norm_le (by positivity)).2
    intro t
    rw [Real.norm_eq_abs]
    apply bound T n a (extF f) hT hn ha (cF f) hl ‖f‖ (norm_nonneg _) _ t t.property
    intro x _
    exact (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm (projIcc 0 T hT.le x))
  refine ⟨A.mkContinuous (1/n) hbound, A.mkContinuous_norm_le (by positivity) hbound, ?_⟩
  intro f
  refine ⟨y f, (spec f).1, (spec f).2.1, fun t => rfl, ?_⟩
  intro t
  have hd := (spec f).2.2 t
  have hele : extF f t = f t := by
    unfold extF
    rw [projIcc_of_mem hT.le t.property]
  rw [hele] at hd
  exact hd

end Manuscript15.ReviewV4.Inverse
end
#print axioms Manuscript15.ReviewV4.Inverse.periodicOperator

/-! M15 v4, Proposition 15.16, p. 326, paragraph following (1481).
The linear inverse is an input. The nonlinear correction, including
existence and uniqueness on the indicated closed ball, is constructed here.
Only submultiplicativity is needed for the ring norm. -/

namespace Manuscript15.ReviewV4.Correction
noncomputable section

variable {A : Type*} [NormedCommRing A] [NormedSpace ℝ A]

def update (L : A →L[ℝ] A) (e u : A) : A := L (-e-u^2)

theorem linearBound (L : A →L[ℝ] A) (n : ℝ) (hL : ‖L‖ ≤ 1/n) (x : A) :
    ‖L x‖ ≤ ‖x‖/n := by
  calc
    ‖L x‖ ≤ ‖L‖*‖x‖ := L.le_opNorm x
    _ ≤ (1/n)*‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    _ = ‖x‖/n := by ring

/-- A closed ball invariant under the actual nonlinear map. -/
theorem invariantBall (L : A →L[ℝ] A) (e : A) (n r : ℝ)
    (hn : 0 < n) (hr : 0 ≤ r) (hsmall : r ≤ n/4)
    (hL : ‖L‖ ≤ 1/n) (he : ‖e‖ ≤ n*r/2) :
    Set.MapsTo (update L e) (Metric.closedBall (0 : A) r) (Metric.closedBall (0 : A) r) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  unfold update
  refine (linearBound L n hL _).trans ((div_le_iff₀ hn).mpr ?_)
  calc
    ‖-e-u^2‖ ≤ ‖-e‖+‖u^2‖ := norm_sub_le _ _
    _ ≤ n*r/2+r*r := by
      rw [norm_neg, pow_two]
      exact add_le_add he ((norm_mul_le u u).trans (mul_le_mul hu hu (norm_nonneg u) hr))
    _ ≤ r*n := by
      linarith only [mul_le_mul_of_nonneg_right hsmall hr, mul_nonneg hn.le hr]

/-- The norm estimate on L and 2r ≤ n/2 give a contraction factor at most 1/2. -/
theorem halfDistance (L : A →L[ℝ] A) (e : A) (n r : ℝ)
    (hn : 0 < n) (hsmall : r ≤ n/4) (hL : ‖L‖ ≤ 1/n)
    (u v : A) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    dist (update L e u) (update L e v) ≤ (1/2 : ℝ)*dist u v := by
  have hsum : ‖v+u‖ ≤ n/2 := (norm_add_le v u).trans (by linarith only [hu, hv, hsmall])
  rw [dist_eq_norm, dist_eq_norm]
  unfold update
  rw [← map_sub, show (-e-u^2)-(-e-v^2) = (v+u)*(v-u) by ring]
  refine (linearBound L n hL _).trans ((div_le_iff₀ hn).mpr ?_)
  calc
    ‖(v+u)*(v-u)‖ ≤ ‖v+u‖*‖v-u‖ := norm_mul_le _ _
    _ ≤ n/2*‖v-u‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = 1/2*‖u-v‖*n := by rw [norm_sub_rev v u]; ring

variable [CompleteSpace A]

/-- Existence by Banach on the invariant complete subset. Uniqueness is
    asserted inside that ball, including the possible radius zero. -/
theorem existsUnique (L : A →L[ℝ] A) (e : A) (n r : ℝ)
    (hn : 0 < n) (hr : 0 ≤ r) (hsmall : r ≤ n/4)
    (hL : ‖L‖ ≤ 1/n) (he : ‖e‖ ≤ n*r/2) :
    ∃! u : A, ‖u‖ ≤ r ∧ u = L (-e-u^2) := by
  let S := Metric.closedBall (0 : A) r
  have hm : Set.MapsTo (update L e) S S := invariantBall L e n r hn hr hsmall hL he
  have hcomplete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hzero : (0 : A) ∈ S := Metric.mem_closedBall_self hr
  have hnorm (u : A) (hu : u ∈ S) : ‖u‖ ≤ r := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hu
  let K : NNReal := ⟨1/2, by norm_num⟩
  have hc : ContractingWith K (hm.restrict (update L e) S S) := by
    constructor
    · change (1 : ℝ)/2 < 1
      norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      exact halfDistance L e n r hn hsmall hL u.val v.val
        (hnorm _ u.property) (hnorm _ v.property)
  obtain ⟨u, hu, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hm hc hzero (edist_ne_top _ _)
  have hu' := hnorm u hu
  refine ⟨u, ⟨hu', hfix.eq.symm⟩, ?_⟩
  rintro v ⟨hv, hvfix⟩
  have h := halfDistance L e n r hn hsmall hL v u hv hu'
  rw [show update L e v = v from hvfix.symm, hfix.eq] at h
  exact dist_le_zero.mp (by linarith only [h])

/-- An explicit large-index condition for the order-21 correction. -/
theorem radius21_le (n C : ℝ) (hn : 0 < n) (hlarge : 8*C ≤ n^22) :
    2*C/n^21 ≤ n/4 := by
  apply (div_le_iff₀ (pow_pos hn 21)).mpr
  rw [show n/4*n^21 = n^22/4 by ring]
  linarith only [hlarge]

/-- A residual of size C/n^20 admits a unique correction bounded by 2C/n^21. -/
theorem order21 (L : A →L[ℝ] A) (e : A) (n C : ℝ)
    (hn : 0 < n) (hC : 0 ≤ C) (hlarge : 8*C ≤ n^22)
    (hL : ‖L‖ ≤ 1/n) (he : ‖e‖ ≤ C/n^20) :
    ∃! u : A, ‖u‖ ≤ 2*C/n^21 ∧ u = L (-e-u^2) := by
  refine existsUnique L e n (2*C/n^21) hn (by positivity) (radius21_le n C hn hlarge) hL ?_
  rw [show n*(2*C/n^21)/2 = C/n^20 by field_simp [hn.ne'] <;> ring]
  exact he

end
end Manuscript15.ReviewV4.Correction

#print axioms Manuscript15.ReviewV4.Correction.linearBound
#print axioms Manuscript15.ReviewV4.Correction.invariantBall
#print axioms Manuscript15.ReviewV4.Correction.halfDistance
#print axioms Manuscript15.ReviewV4.Correction.existsUnique
#print axioms Manuscript15.ReviewV4.Correction.radius21_le
#print axioms Manuscript15.ReviewV4.Correction.order21

namespace Manuscript15.ReviewV4
open Set

/-- Analytic step of 15.16. Given the residual estimate of the truncated
expansion, obtain a genuine positive Riccati solution on a period, with
matching endpoint values and an explicit error at the next order. -/
theorem positiveRiccati21 (T n B : ℝ) (P E V : ℝ → ℝ)
    (hT : 0 < T) (hn : 0 < n) (hB : 0 ≤ B) (hlarge : 8*B ≤ n^22)
    (hP : Continuous P) (hE : Continuous E) (hper : P 0 = P T)
    (hlo : ∀ t ∈ Icc 0 T, n/2 ≤ P t)
    (hres : ∀ t ∈ Icc 0 T, |E t| ≤ B/n^20)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt P (V t - P t ^ 2 + E t) t) :
    ∃ p : ℝ → ℝ, Continuous p ∧ p 0 = p T ∧
      (∀ t ∈ Icc 0 T, n/4 ≤ p t) ∧
      (∀ t ∈ Icc 0 T, |p t - P t| ≤ 2*B/n^21) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t := by
  have ha : Continuous (fun t => 2 * P t) := continuous_const.mul hP
  obtain ⟨L,hL,hsolve⟩ := Inverse.periodicOperator T n (fun t => 2 * P t)
    hT hn ha (by intro t ht; change n ≤ 2 * P t; linarith only [hlo t ht])
  let e : C(Icc (0:ℝ) T, ℝ) := ⟨fun t => E t, hE.comp continuous_subtype_val⟩
  have he : ‖e‖ ≤ B/n^20 := by
    apply (e.norm_le (by positivity)).2
    intro t
    rw [Real.norm_eq_abs]
    exact hres t t.property
  obtain ⟨u, ⟨hu, hfix⟩, _⟩ := Correction.order21 L e n B hn hB hlarge hL he
  obtain ⟨w,hw,hwper,hwu,hwd⟩ := hsolve (-e-u^2)
  have hval (t : Icc (0:ℝ) T) : u t = w t := by
    exact (congrArg (fun g : C(Icc (0:ℝ) T, ℝ) => g t) hfix).trans (hwu t)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : |w t| ≤ 2*B/n^21 := by
    have h := (u.norm_coe_le_norm ⟨t,ht⟩).trans hu
    rw [Real.norm_eq_abs, hval] at h
    exact h
  refine ⟨fun t => P t + w t, hP.add hw, congrArg₂ (· + ·) hper hwper, ?_, ?_, ?_⟩
  · intro t ht
    have hw' := (abs_le.mp (hb t ht)).1
    linarith only [hw', hlo t ht, Correction.radius21_le n B hn hlarge]
  · intro t ht
    simpa only [add_sub_cancel_left] using hb t ht
  · intro t ht
    let s : Icc (0:ℝ) T := ⟨t, ht⟩
    have hk := hwd s
    rw [pow_two u] at hk
    change HasDerivAt w (-E t - u s * u s - 2 * P t * w t) t at hk
    rw [hval s] at hk
    have hj := (hd t ht).add hk
    change HasDerivAt (fun x => P x + w x) (V t - (P t + w t)^2) t
    rw [show V t - (P t + w t)^2 =
      (V t - P t^2 + E t) + (-E t - w t*w t - 2*P t*w t) by ring]
    exact hj

end Manuscript15.ReviewV4
#print axioms Manuscript15.ReviewV4.positiveRiccati21

/-!
M15, Proposition 15.16. From a Riccati solution on one period to a
growing Floquet multiplier. The transfer map is obtained by reduction of
order and proved to act on *every* solution. No spectral assumption is used.
-/

noncomputable section
namespace Manuscript15.ReviewV4.Multiplier

open Set

set_option maxHeartbeats 800000

variable {p q V : ℝ → ℝ} {T n C : ℝ}

def wave (p : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..t, p s)

def velocity (p : ℝ → ℝ) (t : ℝ) : ℝ := p t * wave p t

theorem wave_pos (p : ℝ → ℝ) (t : ℝ) : 0 < wave p t := Real.exp_pos _

theorem wave_zero (p : ℝ → ℝ) : wave p 0 = 1 := by simp [wave]

theorem wave_deriv (hp : Continuous p) (t : ℝ) :
    HasDerivAt (wave p) (p t * wave p t) t := by
  rw [mul_comm]
  exact (hp.integral_hasStrictDerivAt 0 t).hasDerivAt.exp

theorem velocity_deriv (hp : Continuous p) (t : ℝ)
    (hR : HasDerivAt p (V t - p t ^ 2) t) :
    HasDerivAt (velocity p) (V t * wave p t) t := by
  rw [show V t * wave p t = (V t - p t ^ 2) * wave p t +
      p t * (p t * wave p t) by ring]
  exact hR.mul (wave_deriv hp t)

def Solves (V : ℝ → ℝ) (T : ℝ) (y v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt y (v t) t ∧ HasDerivAt v (V t * y t) t

def Propagates (V : ℝ → ℝ) (T : ℝ) (M : Module.End ℝ (ℝ × ℝ)) : Prop :=
  ∀ y v : ℝ → ℝ, Solves V T y v → M (y 0, v 0) = (y T, v T)

theorem wave_solves (hp : Continuous p)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t) :
    Solves V T (wave p) (velocity p) ∧ (wave p 0, velocity p 0) = (1, p 0) := by
  refine ⟨fun t ht => ⟨wave_deriv hp t, velocity_deriv hp t (hR t ht)⟩, ?_⟩
  simp [velocity, wave_zero]

theorem wave_gt_one (hT : 0 < T) (hp : Continuous p)
    (hpos : ∀ t ∈ Icc 0 T, 0 < p t) : 1 < wave p T := by
  apply Real.one_lt_exp_iff.mpr
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  exact intervalIntegral.integral_pos hT hp.continuousOn
    (fun t ht => (hpos t ⟨ht.1.le, ht.2⟩).le) ⟨0, hz, hpos 0 hz⟩

/-- The second solution is the product of the first with this primitive. -/
def reduction (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, 1 / wave p s ^ 2

theorem reduction_zero (p : ℝ → ℝ) : reduction p 0 = 0 := by simp [reduction]

theorem reduction_deriv (hp : Continuous p) (t : ℝ) :
    HasDerivAt (reduction p) (1 / wave p t ^ 2) t := by
  have hu : Continuous (wave p) :=
    continuous_iff_continuousAt.mpr fun x => (wave_deriv hp x).continuousAt
  have hf : Continuous (fun s => 1 / wave p s ^ 2) :=
    continuous_const.div (hu.pow 2) (fun s => pow_ne_zero 2 (wave_pos p s).ne')
  exact (hf.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Real two-dimensional transfer map on the data (value, derivative). -/
def transfer (p : ℝ → ℝ) (T : ℝ) : Module.End ℝ (ℝ × ℝ) where
  toFun x := (wave p T * (x.1 + (x.2 - p 0 * x.1) * reduction p T),
    velocity p T * (x.1 + (x.2 - p 0 * x.1) * reduction p T) +
      (x.2 - p 0 * x.1) / wave p T)
  map_add' := by
    intro x y
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro a x
    apply Prod.ext <;> simp <;> ring

/-- Every pair of initial conditions is realized by the transfer formula. -/
theorem transfer_solves (hp : Continuous p)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t) (x : ℝ × ℝ) :
    Solves V T (fun t => (transfer p t x).1) (fun t => (transfer p t x).2) ∧
    transfer p 0 x = x := by
  let c := x.2 - p 0 * x.1
  let b : ℝ → ℝ := fun t => x.1 + c * reduction p t
  constructor
  · intro t ht
    have hu := (wave_pos p t).ne'
    have hd : HasDerivAt (wave p) (velocity p t) t := wave_deriv hp t
    have hb : HasDerivAt b (c * (1 / wave p t ^ 2)) t :=
      ((reduction_deriv hp t).const_mul c).const_add x.1
    constructor
    · change HasDerivAt (fun s => wave p s * b s)
        (velocity p t * b t + c / wave p t) t
      rw [show velocity p t * b t + c / wave p t =
        velocity p t * b t + wave p t * (c * (1 / wave p t ^ 2)) by
          field_simp [hu] <;> ring]
      exact hd.mul hb
    · change HasDerivAt (fun s => velocity p s * b s + c / wave p s)
        (V t * (wave p t * b t)) t
      rw [show V t * (wave p t * b t) =
        (V t * wave p t * b t + velocity p t * (c * (1 / wave p t ^ 2))) +
        (0 * wave p t - c * velocity p t) / wave p t ^ 2 by
          field_simp [hu] <;> ring]
      exact ((velocity_deriv hp t (hR t ht)).mul hb).add ((hasDerivAt_const t c).div hd hu)
  · apply Prod.ext <;> simp [transfer, velocity, wave_zero, reduction_zero] <;> ring

theorem const_on_period {f : ℝ → ℝ} (hd : ∀ t ∈ Icc 0 T, HasDerivAt f 0 t)
    (t : ℝ) (ht : t ∈ Icc 0 T) : f t = f 0 := by
  have hz : (∫ _s in (0 : ℝ)..t, (0 : ℝ)) = f t - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ => (0 : ℝ))
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hd s ⟨hs.1, hs.2.trans ht.2⟩
    · exact continuous_const.intervalIntegrable _ _
  exact sub_eq_zero.mp (by simpa using hz.symm)

/-- Constancy of the Wronskian and reduction of order identify the
endpoint data for an arbitrary solution, with no uniqueness hypothesis. -/
theorem transfer_propagates (hT : 0 < T) (hp : Continuous p)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t) :
    Propagates V T (transfer p T) := by
  intro y v hs
  let c := v 0 - p 0 * y 0
  let W := fun t => wave p t * v t - velocity p t * y t
  have hd (t : ℝ) : HasDerivAt (wave p) (velocity p t) t := wave_deriv hp t
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt W 0 t := by
    have h := ((hd t).mul (hs t ht).2).sub ((velocity_deriv hp t (hR t ht)).mul (hs t ht).1)
    rw [show velocity p t * v t + wave p t * (V t * y t) -
        (V t * wave p t * y t + velocity p t * v t) = 0 by ring] at h
    exact h
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) : wave p t * v t - velocity p t * y t = c := by
    have hw0 : W 0 = c := by simp [W, velocity, wave_zero, c]
    exact (const_on_period hw t ht).trans hw0
  let G := fun t => y t / wave p t - c * reduction p t
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt G 0 t := by
    have h := (hs t ht).1.div (hd t) (wave_pos p t).ne'
    rw [show v t * wave p t - y t * velocity p t = c by
      rw [mul_comm (v t), mul_comm (y t)]; exact hW t ht] at h
    have hh := h.sub ((reduction_deriv hp t).const_mul c)
    rw [show c / wave p t ^ 2 - c * (1 / wave p t ^ 2) = 0 by ring] at hh
    exact hh
  have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hG : y T / wave p T - c * reduction p T = y 0 := by
    have hg0 : G 0 = y 0 := by simp [G, wave_zero, reduction_zero]
    exact (const_on_period hg T hT').trans hg0
  have hY : y T = wave p T * (y 0 + c * reduction p T) := by
    rw [mul_comm (wave p T)]
    exact (div_eq_iff (wave_pos p T).ne').mp (sub_eq_iff_eq_add.mp hG)
  have hC : c / wave p T = v T - velocity p T * (y 0 + c * reduction p T) := by
    apply (div_eq_iff (wave_pos p T).ne').mpr
    have h := hW T hT'
    rw [hY] at h
    exact h.symm.trans (by ring)
  apply Prod.ext
  · exact hY.symm
  · change velocity p T * (y 0 + c * reduction p T) + c / wave p T = v T
    rw [hC]
    ring

theorem transfer_unique (hp : Continuous p)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t)
    {M : Module.End ℝ (ℝ × ℝ)} (hM : Propagates V T M) : M = transfer p T := by
  apply LinearMap.ext
  intro x
  obtain ⟨hs, hx⟩ := transfer_solves hp hR x
  have h := hM _ _ hs
  change M (transfer p 0 x) = transfer p T x at h
  rwa [hx] at h

theorem eigenvector (hp : Continuous p) (hend : p 0 = p T)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t)
    {M : Module.End ℝ (ℝ × ℝ)} (hM : Propagates V T M) :
    Module.End.HasEigenvector M (wave p T) (1, p 0) := by
  obtain ⟨hs, hz⟩ := wave_solves hp hR
  have h := hM _ _ hs
  rw [hz] at h
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [h]
    apply Prod.ext <;> simp [velocity, ← hend, mul_comm]
  · intro hx
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst hx
    exact one_ne_zero h1

theorem growing_multiplier (hT : 0 < T) (hp : Continuous p) (hend : p 0 = p T)
    (hpos : ∀ t ∈ Icc 0 T, 0 < p t)
    (hR : ∀ t ∈ Icc 0 T, HasDerivAt p (V t - p t ^ 2) t) :
    Propagates V T (transfer p T) ∧
    Module.End.HasEigenvector (transfer p T) (wave p T) (1, p 0) ∧
    1 < wave p T ∧ Real.log (wave p T) = ∫ s in (0 : ℝ)..T, p s := by
  have hM := transfer_propagates hT hp hR
  exact ⟨hM, eigenvector hp hend hR hM, wave_gt_one hT hp hpos, Real.log_exp _⟩

/-- Integration over one period preserves the order of the uniform
Riccati correction. Here q is the approximation before correction. -/
theorem log_error_order21 (hT : 0 < T) (hp : Continuous p) (hq : Continuous q)
    (hb : ∀ t ∈ Icc 0 T, |p t - q t| ≤ 2*C/n^21) :
    |Real.log (wave p T) - ∫ s in (0 : ℝ)..T, q s| ≤ 2*C*T/n^21 := by
  have h : ‖∫ s in (0 : ℝ)..T, p s - q s‖ ≤ 2*C/n^21 * |T - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => p s - q s)
    intro s hs
    rw [uIoc_of_le hT.le] at hs
    rw [Real.norm_eq_abs]
    exact hb s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub
    (hp.intervalIntegrable 0 T) (hq.intervalIntegrable 0 T), sub_zero, abs_of_pos hT] at h
  rw [wave, Real.log_exp]
  exact h.trans_eq (by ring)

end Manuscript15.ReviewV4.Multiplier
end

#print axioms Manuscript15.ReviewV4.Multiplier.wave_pos
#print axioms Manuscript15.ReviewV4.Multiplier.wave_zero
#print axioms Manuscript15.ReviewV4.Multiplier.wave_deriv
#print axioms Manuscript15.ReviewV4.Multiplier.velocity_deriv
#print axioms Manuscript15.ReviewV4.Multiplier.wave_solves
#print axioms Manuscript15.ReviewV4.Multiplier.wave_gt_one
#print axioms Manuscript15.ReviewV4.Multiplier.reduction_zero
#print axioms Manuscript15.ReviewV4.Multiplier.reduction_deriv
#print axioms Manuscript15.ReviewV4.Multiplier.transfer_solves
#print axioms Manuscript15.ReviewV4.Multiplier.const_on_period
#print axioms Manuscript15.ReviewV4.Multiplier.transfer_propagates
#print axioms Manuscript15.ReviewV4.Multiplier.transfer_unique
#print axioms Manuscript15.ReviewV4.Multiplier.eigenvector
#print axioms Manuscript15.ReviewV4.Multiplier.growing_multiplier
#print axioms Manuscript15.ReviewV4.Multiplier.log_error_order21

namespace Manuscript15.ReviewV4
open Set Multiplier

/-- Passage from a uniform residual bound to an expanding multiplier
for the actual equation y''=V y. No inverse, fixed point, solution,
transfer matrix or eigenvalue is assumed. The estimates on the
truncated P remain separate algebraic and regularity obligations. -/
theorem residualToFloquet (T n B : ℝ) (P E V : ℝ → ℝ)
    (hT : 0 < T) (hn : 0 < n) (hB : 0 ≤ B) (hlarge : 8*B ≤ n^22)
    (hP : Continuous P) (hE : Continuous E) (hper : P 0 = P T)
    (hlo : ∀ t ∈ Icc 0 T, n/2 ≤ P t)
    (hres : ∀ t ∈ Icc 0 T, |E t| ≤ B/n^20)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt P (V t - P t ^ 2 + E t) t) :
    ∃ (M : Module.End ℝ (ℝ × ℝ)) (μ b : ℝ),
      Propagates V T M ∧ (∀ N, Propagates V T N → N = M) ∧
      Module.End.HasEigenvector M μ (1,b) ∧
      1 < μ ∧ |Real.log μ - ∫ t in (0:ℝ)..T, P t| ≤ 2*B*T/n^21 := by
  obtain ⟨p, hp, hend, hmin, herr, hR⟩ :=
    positiveRiccati21 T n B P E V hT hn hB hlarge hP hE hper hlo hres hd
  have hpos : ∀ t ∈ Icc 0 T, 0 < p t :=
    fun t ht => lt_of_lt_of_le (by positivity : 0 < n/4) (hmin t ht)
  obtain ⟨hM, heig, hμ, _⟩ := growing_multiplier hT hp hend hpos hR
  exact ⟨transfer p T, wave p T, p 0, hM, fun _ h => transfer_unique hp hR h,
    heig, hμ, log_error_order21 hT hp hP herr⟩

end Manuscript15.ReviewV4
#print axioms Manuscript15.ReviewV4.residualToFloquet
