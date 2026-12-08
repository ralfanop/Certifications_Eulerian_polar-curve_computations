import UniformLanczos.Theorem516FrozenInverse20261205
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualFiniteJetDefect20261205
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.Theorem516FrozenInverse20261205
namespace UniformLanczos.ActualInfiniteJetHolomorphy20261208

/-- The previously certified uniform growth estimate, specialized to
the literal fixed-profile jets on a complex open set. -/
theorem uniform_jet_growth (b : Profiles) (a : ℝ) (U : Set ℂ)
    (A c : ℝ) (N : ℕ) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ z ∈ U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖ ≤ A*Real.exp (-c*d i m))
    (j : ℤ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q ≤ N, ∀ z ∈ U, ∀ i : ℤ,
      ‖resolventJet b a z q i j‖ ≤ D*W i^q := by
  let B : ℝ := ∑ k ∈ range (N+1), bondMajorant b a k
  have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => bond_majorant_nonneg b a k)
  have hBond (k : ℕ) (hk : k ≤ N) (m : ℤ) :
      |bondJet b a k m| ≤ B*W m^k := by
    have h := Finset.single_le_sum
      (f := fun k => bondMajorant b a k)
      (fun k _ => bond_majorant_nonneg b a k)
      (Finset.mem_range.mpr (show k<N+1 by omega))
    exact (actual_bond_polynomial_bound b a k m).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (by positivity : 0 ≤ 1+|(m:ℝ)|) k))
  obtain ⟨D,hD,h⟩ := actual_jet_growth
    (fun _ : U => b) (fun _ : U => a) (fun z : U => (z:ℂ)) j A c B N
    hA hc hB (fun z i m => hK z z.property i m)
    (fun z k m hk => hBond k hk m)
  exact ⟨D,hD,fun q hq z hz i => h q hq ⟨z,hz⟩ i⟩

/-- Uniform summable majorant for the exact two-bond insertion.
This uses the termwise part of the already certified weighted action
estimate, not a bounded-operator interpretation of a polynomial jet. -/
theorem insertion_normal_majorant (b : Profiles) (a : ℝ) (U : Set ℂ)
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ z ∈ U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖ ≤ A*Real.exp (-c*d i m))
    (p k : ℕ) (i j : ℤ) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ m z, z ∈ U →
      ‖frozenKernel (b 0 a) z i m *
        ((bondJet b a k m:ℂ)*resolventJet b a z p (m-1) j +
         (bondJet b a k (m+1):ℂ)*resolventJet b a z p (m+1) j)‖ ≤ M m := by
  obtain ⟨D,hD,hgrowth⟩ := uniform_jet_growth b a U A c p hA hc hK j
  let B := bondMajorant b a k
  let Q := 2*A*B*D*2^(p+k)*W i^(p+k)*C c (p+k)
  refine ⟨fun m => Q*((1+d i m)^2)⁻¹, (shifted_envelope_summable i).mul_left Q, ?_⟩
  intro m z hz
  exact weighted_action_term_bound (frozenKernel (b 0 a) z)
    (bondJet b a k) (fun l => resolventJet b a z p l j)
    A c B D p k hA hc (bond_majorant_nonneg b a k) hD
    (hK z hz) (actual_bond_polynomial_bound b a k)
    (fun l => hgrowth p le_rfl z hz l) i m

/-- Absolute convergence is a conclusion for every insertion on U. -/
theorem insertion_absolutely_summable (b : Profiles) (a : ℝ) (U : Set ℂ)
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ z ∈ U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖ ≤ A*Real.exp (-c*d i m))
    (p k : ℕ) (i j : ℤ) (z : ℂ) (hz : z ∈ U) :
    Summable (fun m : ℤ => ‖frozenKernel (b 0 a) z i m *
      ((bondJet b a k m:ℂ)*resolventJet b a z p (m-1) j +
       (bondJet b a k (m+1):ℂ)*resolventJet b a z p (m+1) j)‖) := by
  obtain ⟨M,hM,hbound⟩ := insertion_normal_majorant b a U A c hA hc hK p k i j
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound m z hz) hM

/-- Every actual finite-order jet is holomorphic on an open set with
uniform frozen decay. The classical Weierstrass theorem is imported
from Mathlib. The induction is over the literal recursive definition. -/
theorem actual_jet_holomorphic_on (b : Profiles) (a : ℝ) (U : Set ℂ)
    (hU : IsOpen U) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ z ∈ U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖ ≤ A*Real.exp (-c*d i m))
    (hhol : ∀ i j, DifferentiableOn ℂ (fun z => frozenKernel (b 0 a) z i j) U)
    (q : ℕ) (i j : ℤ) :
    DifferentiableOn ℂ (fun z => resolventJet b a z q i j) U := by
  induction q using Nat.strong_induction_on generalizing i j with
  | h q ih =>
    cases q with
    | zero =>
      simpa only [resolvent_zero] using hhol i j
    | succ n =>
      simp only [resolventJet]
      apply DifferentiableOn.fun_sum
      intro k _
      have hk := (k : Fin (n+1)).isLt
      have hp : n-k.val < n+1 := by omega
      obtain ⟨M,hM,hbound⟩ :=
        insertion_normal_majorant b a U A c hA hc hK (n-k.val) (k.val+1) i j
      unfold resolventStep
      apply Complex.differentiableOn_tsum_of_summable_norm hM _ hU hbound
      intro m
      have hleft : DifferentiableOn ℂ
          (fun _ : ℂ => (bondJet b a (k.val+1) m:ℂ)) U := differentiableOn_const (bondJet b a (k.val+1) m : ℂ)
      have hright : DifferentiableOn ℂ
          (fun _ : ℂ => (bondJet b a (k.val+1) (m+1):ℂ)) U := differentiableOn_const (bondJet b a (k.val+1) (m+1) : ℂ)
      exact (hhol i m).mul
        ((hleft.mul (ih (n-k.val) hp (m-1) j)).add
         (hright.mul (ih (n-k.val) hp (m+1) j)))

/-- Local form, without requiring a single decay constant on the
whole unbounded resolvent domain. -/
theorem actual_jet_holomorphic_local (b : Profiles) (a : ℝ) (V : Set ℂ)
    (hloc : ∀ z ∈ V, ∃ (U : Set ℂ) (A c : ℝ),
      IsOpen U ∧ z ∈ U ∧ 0 ≤ A ∧ 0 < c ∧
      (∀ w ∈ U, ∀ i m, ‖frozenKernel (b 0 a) w i m‖ ≤ A*Real.exp (-c*d i m)) ∧
      (∀ i j, DifferentiableOn ℂ (fun w => frozenKernel (b 0 a) w i j) U))
    (q : ℕ) (i j : ℤ) :
    ∀ z ∈ V, DifferentiableAt ℂ (fun w => resolventJet b a w q i j) z := by
  intro z hz
  obtain ⟨U,A,c,hU,hzU,hA,hc,hK,hhol⟩ := hloc z hz
  have hd := actual_jet_holomorphic_on b a U hU A c hA hc hK hhol q i j z hzU
  exact hd.differentiableAt (hU.mem_nhds hzU)

end UniformLanczos.ActualInfiniteJetHolomorphy20261208

#print axioms UniformLanczos.ActualInfiniteJetHolomorphy20261208.uniform_jet_growth
#print axioms UniformLanczos.ActualInfiniteJetHolomorphy20261208.insertion_normal_majorant
#print axioms UniformLanczos.ActualInfiniteJetHolomorphy20261208.insertion_absolutely_summable
#print axioms UniformLanczos.ActualInfiniteJetHolomorphy20261208.actual_jet_holomorphic_on
#print axioms UniformLanczos.ActualInfiniteJetHolomorphy20261208.actual_jet_holomorphic_local
