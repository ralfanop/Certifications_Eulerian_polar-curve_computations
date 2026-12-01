import EulerianGrothendieck.JacobiGeneralContourComposition20261201
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Filter Finset Set MeasureTheory Metric
open scoped Topology ENNReal
namespace M12GeneralCauchyDeformation
open M12BilateralJacobi M12JacobiPropagation M12GeneralContourComposition
open M12AnalyticResolvent M12NormalizedCauchy M12LocalJetCutoff M12RecurrenceAllOrder

theorem general_inverse_near_zero (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ)
    (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) :
    ∀ᶠ e : ℂ in 𝓝 0, (z • (1:Op)-jetFamily (J u) jet R N e)*
      resolvent (jetFamily (J u) jet R N e) z = 1 := by
  let F : ℂ → Op := fun e => z • (1:Op)-jetFamily (J u) jet R N e
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr (fun e =>
      (analyticAt_const.sub (jetFamily_analytic (J u) jet R N e)).continuousAt)
  have hu : IsUnit (F 0) := by
    unfold F
    rw [jetFamily_zero,← Algebra.algebraMap_eq_smul_one]
    exact hz
  have he : ∀ᶠ e in 𝓝 (0:ℂ), IsUnit (F e) :=
    (Units.isOpen.preimage hc).mem_nhds hu
  filter_upwards [he] with e h
  have h' : z ∈ resolventSet ℂ (jetFamily (J u) jet R N e) := by
    rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one]
    exact h
  exact (resolvent_inverse_equations _ _ h').1

theorem general_inverse_product_coeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) :
    (∑ i ∈ range (n+1), taylor (inverseFactor u jet R N z) i *
       taylor (inverseFamily u jet R N z) (n-i)) =
       if n=0 then 1 else 0 := by
  have hf : AnalyticAt ℂ (inverseFactor u jet R N z) 0 :=
    analyticAt_const.sub (jetFamily_analytic (J u) jet R N 0)
  have hg : AnalyticAt ℂ (inverseFamily u jet R N z) 0 :=
    actual_jet_holomorphic u jet R N z hz
  rw [← taylor_product _ _ n hf hg]
  have he : (fun e => inverseFactor u jet R N z e * inverseFamily u jet R N z e) =ᶠ[𝓝 (0:ℂ)] (fun _ => (1:Op)) :=
    general_inverse_near_zero u jet R N z hz
  rw [taylor_congr _ _ he,taylor_const]

theorem general_inverse_taylor_recursion (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) (hn : n < N) :
    taylor (inverseFamily u jet R N z) (n+1) =
      resolvent (J u) z * ∑ k : Fin (n+1),
        jetOperator jet (k.val+1) R * taylor (inverseFamily u jet R N z) (n-k.val) := by
  let F := inverseFactor u jet R N z
  let G := inverseFamily u jet R N z
  have h := general_inverse_product_coeff u jet R N (n+1) z hz
  change (∑ i ∈ range (n+1+1), taylor F i * taylor G (n+1-i)) = _ at h
  rw [if_neg (Nat.succ_ne_zero n),Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero] at h
  have hsum : (∑ i ∈ range (n+1), taylor F (i+1)*taylor G (n+1-(i+1))) =
      -(∑ i ∈ range (n+1), jetOperator jet (i+1) R*taylor G (n-i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < N := by have := Finset.mem_range.mp hi; omega
    rw [show taylor F (i+1) = -jetOperator jet (i+1) R from factor_taylor_succ u jet R N i z hil,
        show n+1-(i+1)=n-i by omega]
    exact neg_mul (jetOperator jet (i+1) R) (taylor G (n-i))
  rw [hsum,show taylor F 0 = z • (1:Op)-J u from factor_taylor_zero u jet R N z] at h
  have he : (z • (1:Op)-J u)*taylor G (n+1) =
      ∑ i ∈ range (n+1), jetOperator jet (i+1) R*taylor G (n-i) := by
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at h ⊢; exact h)
  have hinv := (resolvent_inverse_equations (J u) z hz).2
  have hh := congrArg (fun T : Op => resolvent (J u) z * T) he
  rw [← mul_assoc,hinv,one_mul] at hh
  change taylor G (n+1) = resolvent (J u) z * ∑ k : Fin (n+1), jetOperator jet (k.val+1) R * taylor G (n-k.val)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => jetOperator jet (i+1) R * taylor G (n-i))]
  exact hh

/-- Identification with the manuscript's existing coefficient recursion
at every order not exceeding the polynomial jet truncation. -/
theorem general_inverse_taylor_eq_resolventCoeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) (hn : n ≤ N) :
    taylor (inverseFamily u jet R N z) n =
      resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [inverse_taylor_zero,resolventCoeff_zero]
    | succ n =>
      rw [general_inverse_taylor_recursion u jet R N n z hz (by omega),resolventCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n-k.val) (by omega) (by omega)]


/-- Holomorphy of all actual coefficient operators on the resolvent set. -/
theorem general_coeff_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R n : ℕ) (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) :
    AnalyticAt ℂ (fun w : ℂ =>
      resolventCoeff (resolvent (J u) w) (fun q => jetOperator jet q R) n) z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa only [resolventCoeff_zero] using actual_resolvent_holomorphic (J u) z hz
    | succ n =>
      simp only [resolventCoeff_succ]
      apply (actual_resolvent_holomorphic (J u) z hz).mul
      have he : (fun w : ℂ => ∑ k : Fin (n+1),
        jetOperator jet (k.val+1) R *
          resolventCoeff (resolvent (J u) w) (fun q => jetOperator jet q R) (n-k.val)) =
        ∑ k : Fin (n+1), (fun w : ℂ => jetOperator jet (k.val+1) R *
          resolventCoeff (resolvent (J u) w) (fun q => jetOperator jet q R) (n-k.val)) := by
        funext w
        rw [Finset.sum_apply]
      rw [he]
      exact Finset.analyticAt_sum _ (fun k _ => analyticAt_const.mul (ih (n-k.val) (by omega)))

theorem general_coeff_entry_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R n : ℕ) (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) (k l : ℤ) :
    AnalyticAt ℂ (fun w : ℂ => entry
      (resolventCoeff (resolvent (J u) w) (fun q => jetOperator jet q R) n) k l) z :=
  ((entryMap k l).analyticAt _).comp (general_coeff_holomorphic u jet R n z hz)

/-- The actual normalized inverse derivative equals the recursive
coefficient, also for spectral parameters of modulus at most one. -/
theorem general_actual_entry_taylor (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R N n : ℕ) (z : ℂ) (hz : z ∈ resolventSet ℂ (J u)) (hn : n ≤ N) (k l : ℤ) :
    entry (taylor (inverseFamily u jet R N z) n) k l =
      entry (resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n) k l := by
  rw [general_inverse_taylor_eq_resolventCoeff u jet R N n z hz hn]

/-- Holomorphy after removal of a cutoff follows from locally uniform
convergence on the open spectral domain, using the complex uniform limit theorem. -/
theorem analytic_chain_of_locally_uniform (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (qs : List ℕ) (k l : ℤ) (S : Set ℂ) (hS : IsOpen S)
    (hz : S ⊆ resolventSet ℂ (J u))
    (hconv : TendstoLocallyUniformlyOn
      (fun R : ℕ => fun z : ℂ => entry (cutoffChain (resolvent (J u) z) jet R qs) k l)
      (fun z : ℂ => fullChain (resolvent (J u) z) jet l qs k) atTop S) :
    AnalyticOnNhd ℂ (fun z : ℂ => fullChain (resolvent (J u) z) jet l qs k) S := by
  apply DifferentiableOn.analyticOnNhd _ hS
  apply hconv.differentiableOn _ hS
  exact Eventually.of_forall (fun R z h => (actual_chain_entry_holomorphic u jet R qs z (hz h) k l).differentiableAt.differentiableWithinAt)

def spectralIntegrand (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ)
    (f : ℂ → ℂ) (k l : ℤ) (z : ℂ) : ℂ :=
  f z * entry (resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n) k l

theorem spectralIntegrand_holomorphic (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R n : ℕ) (f : ℂ → ℂ) (k l : ℤ) (z : ℂ)
    (hz : z ∈ resolventSet ℂ (J u)) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (spectralIntegrand u jet R n f k l) z :=
  hf.mul (general_coeff_entry_holomorphic u jet R n z hz k l)

/-- Genuine closed-annulus deformation of the spectral coefficient
integral; no assertion that an arbitrary analytic domain contains an annulus. -/
theorem spectral_circle_deformation (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R n : ℕ) (f : ℂ → ℂ) (k l : ℤ) (c : ℂ) (r s : ℝ)
    (hr : 0 < r) (hrs : r ≤ s)
    (hz : closedBall c s \ ball c r ⊆ resolventSet ℂ (J u))
    (hf : ∀ z ∈ closedBall c s \ ball c r, AnalyticAt ℂ f z) :
    (∮ z in C(c, s), spectralIntegrand u jet R n f k l z) =
      ∮ z in C(c, r), spectralIntegrand u jet R n f k l z := by
  have ha (z : ℂ) (h : z ∈ closedBall c s \ ball c r) :
      AnalyticAt ℂ (spectralIntegrand u jet R n f k l) z :=
    spectralIntegrand_holomorphic u jet R n f k l z (hz h) (hf z h)
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrs (Set.countable_empty)
  · exact fun z h => (ha z h).continuousAt.continuousWithinAt
  · intro z h
    apply (ha z _).differentiableAt
    exact ⟨ball_subset_closedBall h.1.1, fun hz => h.1.2 (ball_subset_closedBall hz)⟩

def rectangleIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x+c*Complex.I)) -
  (∫ x : ℝ in a..b, f (x+d*Complex.I)) +
  Complex.I • (∫ y : ℝ in c..d, f (b+y*Complex.I)) -
  Complex.I • (∫ y : ℝ in c..d, f (a+y*Complex.I))

/-- Deformation of one vertical edge through a genuine holomorphic
strip. The integrability assumptions refer only to the four horizontal
segments needed for the exact additive interval identity. -/
theorem rectangle_deform_right (f : ℂ → ℂ) (a b e c d : ℝ)
    (hstrip : DifferentiableOn ℂ f
      {z : ℂ | z.re ∈ uIcc b e ∧ z.im ∈ uIcc c d})
    (hc1 : IntervalIntegrable (fun x : ℝ => f (x+c*Complex.I)) volume a b)
    (hc2 : IntervalIntegrable (fun x : ℝ => f (x+c*Complex.I)) volume b e)
    (hd1 : IntervalIntegrable (fun x : ℝ => f (x+d*Complex.I)) volume a b)
    (hd2 : IntervalIntegrable (fun x : ℝ => f (x+d*Complex.I)) volume b e) :
    rectangleIntegral f a e c d = rectangleIntegral f a b c d := by
  have hs := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨b,c⟩:ℂ) (⟨e,d⟩:ℂ) (by
      intro z hz
      exact hstrip z (by simpa using hz))
  change rectangleIntegral f b e c d = 0 at hs
  have ha := intervalIntegral.integral_add_adjacent_intervals hc1 hc2
  have hb := intervalIntegral.integral_add_adjacent_intervals hd1 hd2
  unfold rectangleIntegral at *
  rw [← ha,← hb]
  linear_combination hs

/-- Deformation of the upper horizontal edge through a holomorphic strip. -/
theorem rectangle_deform_top (f : ℂ → ℂ) (a b c d e : ℝ)
    (hstrip : DifferentiableOn ℂ f
      {z : ℂ | z.re ∈ uIcc a b ∧ z.im ∈ uIcc d e})
    (hb1 : IntervalIntegrable (fun y : ℝ => f (b+y*Complex.I)) volume c d)
    (hb2 : IntervalIntegrable (fun y : ℝ => f (b+y*Complex.I)) volume d e)
    (ha1 : IntervalIntegrable (fun y : ℝ => f (a+y*Complex.I)) volume c d)
    (ha2 : IntervalIntegrable (fun y : ℝ => f (a+y*Complex.I)) volume d e) :
    rectangleIntegral f a b c e = rectangleIntegral f a b c d := by
  have hs := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a,d⟩:ℂ) (⟨b,e⟩:ℂ) (by
      intro z hz
      exact hstrip z (by simpa using hz))
  change rectangleIntegral f a b d e = 0 at hs
  have ha := intervalIntegral.integral_add_adjacent_intervals ha1 ha2
  have hb := intervalIntegral.integral_add_adjacent_intervals hb1 hb2
  unfold rectangleIntegral at *
  rw [← ha,← hb,smul_add,smul_add]
  linear_combination hs

end M12GeneralCauchyDeformation
#print axioms M12GeneralCauchyDeformation.general_inverse_near_zero
#print axioms M12GeneralCauchyDeformation.general_inverse_product_coeff
#print axioms M12GeneralCauchyDeformation.general_inverse_taylor_recursion
#print axioms M12GeneralCauchyDeformation.general_inverse_taylor_eq_resolventCoeff
#print axioms M12GeneralCauchyDeformation.general_coeff_holomorphic
#print axioms M12GeneralCauchyDeformation.general_coeff_entry_holomorphic
#print axioms M12GeneralCauchyDeformation.general_actual_entry_taylor
#print axioms M12GeneralCauchyDeformation.analytic_chain_of_locally_uniform
#print axioms M12GeneralCauchyDeformation.spectralIntegrand_holomorphic
#print axioms M12GeneralCauchyDeformation.spectral_circle_deformation
#print axioms M12GeneralCauchyDeformation.rectangle_deform_right
#print axioms M12GeneralCauchyDeformation.rectangle_deform_top
