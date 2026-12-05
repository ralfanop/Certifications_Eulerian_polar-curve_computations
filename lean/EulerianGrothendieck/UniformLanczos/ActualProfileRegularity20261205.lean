import UniformLanczos.ActualLocalizedAffine20261205
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualProfilePhiDerivative20261204
open UniformLanczos.ActualLocalizedAffine20261205
namespace UniformLanczos.ActualProfileRegularity20261205

/-- The staged recursion preserves analyticity once the actual
holomorphic contour functional and the MRS inverse are analytic. -/
theorem staged_analyticity (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (S : Set ℝ) (hS : S ⊆ Ioi 0)
    (hbase : AnalyticOnNhd ℝ leading S)
    (hden : AnalyticOnNhd ℝ (fun a => 2*deriv UniformLanczos.Profile.H (2*leading a)) S)
    (hG : ∀ b : Profiles, (∀ k, AnalyticOnNhd ℝ (b k) S) →
      ∀ q, AnalyticOnNhd ℝ (fun a => actualG f γ b a q) S) :
    ∀ n k, AnalyticOnNhd ℝ (stage (actualG f γ) n k) S := by
  intro n
  induction n with
  | zero =>
    intro k
    by_cases hk : k=0
    · subst k
      simpa [stage] using hbase
    · simpa [stage,hk] using
        (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) S)
  | succ n ih =>
    intro k
    by_cases hk : k=n+1
    · subst k
      have hstage : stage (actualG f γ) (n+1) (n+1) =
          stepValue (actualG f γ) (stage (actualG f γ) n) n := by simp [stage]
      rw [hstage]
      have h0 : stage (actualG f γ) n 0 = leading := by
        rw [stage_agrees (actualG f γ) n 0 (by omega),profile_zero]
      have hsum : AnalyticOnNhd ℝ (fun a =>
          ∑ k ∈ range n, stage (actualG f γ) n (k+1) a *
            actualG f γ (stage (actualG f γ) n) a (n-k)) S :=
        (range n).analyticOnNhd_fun_sum (fun k hk =>
          (ih (k+1)).mul (hG _ ih (n-k)))
      have hnum := ((ih 0).mul (hG _ ih (n+1))).add hsum
      unfold stepValue
      rw [h0]
      apply AnalyticOnNhd.div
      · simpa only [← h0] using hnum.neg
      · exact hden
      · intro a ha
        exact (recursive_denominator_positive (hS ha)).ne'
    · have he : stage (actualG f γ) (n+1) k = stage (actualG f γ) n k := by
        simp [stage,hk]
      rw [he]
      exact ih k

/-- Uniform margins of the literal leading coefficient on compact
positive proportional-index sets. Uses the already certified inverse
profile continuity and strict spectral edge bound. -/
theorem leading_uniform_margins (S : Set ℝ) (hS : IsCompact S)
    (hne : S.Nonempty) (hpos : S ⊆ Ioi 0) :
    ∃ l u : ℝ, 0 < l ∧ u < 1/4 ∧ ∀ a ∈ S, l ≤ leading a ∧ leading a ≤ u := by
  have hcont : ContinuousOn leading S :=
    (UniformLanczos.Profile.ξ_continuousOn.div_const 2).mono hpos
  obtain ⟨a,ha,hmin⟩ := hS.exists_isMinOn hne hcont
  obtain ⟨b,hb,hmax⟩ := hS.exists_isMaxOn hne hcont
  refine ⟨leading a,leading b,leading_positive (hpos ha),?_,?_⟩
  · exact (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds (hpos hb)).2
  · intro x hx
    exact ⟨hmin hx,hmax hx⟩

/-- Compact derivative control from analyticity on an open
neighborhood; all derivatives are the ordinary unrestricted ones. -/
theorem derivative_continuity_on_open (g : ℝ → ℝ) (U : Set ℝ)
    (hU : IsOpen U) (hg : AnalyticOnNhd ℝ g U) (n : ℕ) :
    ContinuousOn (iteratedDeriv n g) U := by
  have hc : ContDiffOn ℝ n g U := hg.contDiffOn_of_completeSpace
  have h := hc.continuousOn_iteratedDerivWithin (m:=n) le_rfl hU.uniqueDiffOn
  exact h.congr (fun x hx => (iteratedDerivWithin_of_isOpen hU hx).symm)

theorem compact_jet_majorant (b : Profiles) (U S : Set ℝ)
    (hU : IsOpen U) (hS : IsCompact S) (hsub : S ⊆ U)
    (hb : ∀ k, AnalyticOnNhd ℝ (b k) U) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ≤ N, ∀ a ∈ S, ∀ m : ℤ,
      |bondJet b a q m| ≤ B*(1+|(m:ℝ)|)^q := by
  have hcont (q : ℕ) : ContinuousOn (fun a => bondMajorant b a q) S := by
    unfold bondMajorant
    apply continuousOn_finset_sum
    intro k hk
    exact ((derivative_continuity_on_open (b k) U hU (hb k) (q-k)).mono hsub).abs.div_const _
  have hbnd : ∀ q : ℕ, ∃ C : ℝ, ∀ a ∈ S, ‖bondMajorant b a q‖ ≤ C :=
    fun q => hS.exists_bound_of_continuousOn (hcont q)
  choose C hC using hbnd
  let B := ∑ k ∈ range (N+1), |C k|
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro q hq a ha m
  have hnon := bond_majorant_nonneg b a q
  have h := hC q a ha
  rw [Real.norm_eq_abs,abs_of_nonneg hnon] at h
  have hle : bondMajorant b a q ≤ B := by
    exact h.trans ((le_abs_self _).trans (Finset.single_le_sum
      (fun k hk => abs_nonneg (C k)) (mem_range.mpr (by omega))))
  exact (actual_bond_polynomial_bound b a q m).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

end UniformLanczos.ActualProfileRegularity20261205
#print axioms UniformLanczos.ActualProfileRegularity20261205.staged_analyticity
#print axioms UniformLanczos.ActualProfileRegularity20261205.leading_uniform_margins
#print axioms UniformLanczos.ActualProfileRegularity20261205.derivative_continuity_on_open
#print axioms UniformLanczos.ActualProfileRegularity20261205.compact_jet_majorant
