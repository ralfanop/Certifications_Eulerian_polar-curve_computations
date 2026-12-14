import UniformLanczos.M12ActualFullWindowTransfer
import UniformLanczos.ActualUniformAssembly20261205
import UniformLanczos.Theorem516Contract20261205

noncomputable section
open Set Finset
open UniformLanczos.Rate514 UniformLanczos.Rate514ConcreteBridge UniformLanczos.Rate514AveragedKernel
open UniformLanczos.ActualFreudTransfer20261201 UniformLanczos.ActualStabilityInputs20261205
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.Theorem59
open UniformLanczos.M12CombinedWindowCoercivity UniformLanczos.M12ActualFullWindowTransfer
open UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12FullWindowUniformAssembly

structure FullWindowAnalyticData (b : Profiles) (M j L n : ℕ) (t κ Ca Cb Cf : ℝ) where
  F : (ℤ → ℝ) → ℤ → ℝ
  K : ℝ → ℤ → ℤ → ℝ
  indexLower : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), t ≤ (k:ℝ)/(M:ℝ)
  profileBound : ∀ k : ℤ, 0 ≤ higherApprox b (n+1) M k ∧ higherApprox b (n+1) M k ≤ 1/2
  profilePositive : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), 0 < higherApprox b (n+1) M k
  kernelContinuous : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m)
  kernelSymmetric : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ, K τ k m = K τ m k
  fullCoercivity : FullWindowCoercivity (Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L))
    (averageKernel K)
    (fun k : ℤ => (k:ℝ)/((M:ℝ)*actualBond M k*higherApprox b (n+1) M k)) κ
  kernelDecay : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ,
    |K τ k m| ≤ Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹
  derivativePath : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), ∀ τ ∈ uIcc (0:ℝ) 1,
    HasDerivAt (fun s : ℝ => F (higherPath M j L (higherApprox b (n+1) M) s) k)
      (∑ m ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), K τ k m *
        higherDifference M j L (higherApprox b (n+1) M) m) τ
  actualResidual : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
    |Rate514ConcreteResidual.residual F M (actualBond M) k| ≤ Ca/(M:ℝ)^(n+1)
  profileResidual : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
    |Rate514ConcreteResidual.residual F M (higherApprox b (n+1) M) k| ≤ Cb/(M:ℝ)^(n+1)
  locality : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
    |F (higherApprox b (n+1) M) k - F (higherHybrid M j L (higherApprox b (n+1) M)) k| ≤
      ∑' m : ℤ, |higherApprox b (n+1) M m -
        higherHybrid M j L (higherApprox b (n+1) M) m| *
          (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹)

def fullTransferConstant (n : ℕ) (ε c κ Ca Cb Cf : ℝ) : ℝ :=
  2*Real.sqrt (2*(Ca+Cb+Cf*Z2)^2*
    (Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹))/κ

/-- Apply the already certified transfer with the actual bond bounds,
positivity and summability discharged. -/
theorem transfer_literal_full_window (b : Profiles) (M j L n : ℕ)
    (hM : 4 ≤ M) (hj : 0 < j) (hL : 2 ≤ L)
    (ε c t κ Ca Cb Cf : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 < c) (ht : 0 < t) (hκ : 0 < κ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf)
    (hLM : c*(M:ℝ) ≤ L)
    (hs : ε^2*(((n+2:ℕ):ℝ)^2*Cf*Z2) ≤ κ)
    (w : FullWindowAnalyticData b M j L n t κ Ca Cb Cf) :
    |Real.sqrt (betaM M j)/(M:ℝ) -
      ∑ q ∈ range (n+1), b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤
      fullTransferConstant n ε c κ Ca Cb Cf/(M:ℝ)^(n+1) := by
  exact actual_coefficient_transfer_full M j L n (by omega) hj b w.F w.K
    ε c κ Ca Cb Cf hε hε1 hc hκ hCa hCb hCf hL hLM
    (actual_bond_global M hM) w.profileBound
    (fun k hk => actual_bond_positive_in_window M hM t ht k (w.indexLower k hk))
    w.profilePositive w.kernelContinuous w.kernelSymmetric w.fullCoercivity w.kernelDecay
    w.derivativePath w.actualResidual w.profileResidual w.locality
    (fun k hk => hybrid_difference_summable M hM (j:ℤ) k L n
      (higherApprox b (n+1) M) Cf hCf w.profileBound) hs

/-- A compact-uniform rate with a single weight and a single constant.
The auxiliary globally extended profiles c may vary with the compact
set; their central values must be the literal target coefficients b. -/
theorem compact_uniform_full_transfer (b c : Profiles) (S : Set ℝ)
    (hS : S ⊆ Set.Ioi (0:ℝ)) (n M0 : ℕ) (hM0 : 4 ≤ M0)
    (δ t κ Ca Cb Cf : ℝ) (hδ : 0 < δ) (ht : 0 < t) (hκ : 0 < κ)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf)
    (hAgree : ∀ q < n+1, ∀ a ∈ S, c q a = b q a)
    (hWindow : ∀ M j : ℕ, M0 ≤ M → (j:ℝ)/(M:ℝ) ∈ S →
      ∃ L : ℕ, 2 ≤ L ∧ δ*(M:ℝ) ≤ L ∧
        Nonempty (FullWindowAnalyticData c M j L n t κ Ca Cb Cf)) :
    ∃ C : ℝ, 0 < C ∧ ∀ M j : ℕ, M0 ≤ M → (j:ℝ)/(M:ℝ) ∈ S →
      |Real.sqrt (betaM M j)/(M:ℝ) -
        ∑ q ∈ range (n+1), b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤ C/(M:ℝ)^(n+1) := by
  obtain ⟨ε,hε,hε1,hs₀⟩ := uniform_small_weight n Cf (κ/4) hCf (by positivity)
  have hs : ε^2*(((n+2:ℕ):ℝ)^2*Cf*Z2) ≤ κ := by linarith
  let A := fullTransferConstant n ε δ κ Ca Cb Cf
  refine ⟨1+|A|,by positivity,?_⟩
  intro M j hM hj
  have hM4 : 4 ≤ M := hM0.trans hM
  have hm : 0 < (M:ℝ) := by positivity
  have hjr : 0 < (j:ℝ)/(M:ℝ) := hS hj
  have hjp : 0 < j := by
    by_contra! hn
    have he : j=0 := by omega
    subst j
    simp at hjr
  obtain ⟨L,hL,hLM,⟨w⟩⟩ := hWindow M j hM hj
  have hb := transfer_literal_full_window c M j L n hM4 hjp hL
    ε δ t κ Ca Cb Cf hε hε1 hδ ht hκ hCa hCb hCf hLM hs w
  have he : (∑ q ∈ range (n+1), c q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q) =
      ∑ q ∈ range (n+1), b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hAgree q (Finset.mem_range.mp hq) _ hj]
  rw [he] at hb
  exact hb.trans (div_le_div_of_nonneg_right
    (by change A ≤ 1+|A|; linarith [le_abs_self A]) (by positivity))


/-- The exact finite-rate conclusion, with uniform full-operator coercivity
on each compact, not a separate positivity requirement on the Frechet kernel. -/
theorem finite_rate_from_full_windows (b : Profiles) (n : ℕ)
    (hWindows : ∀ S : Set ℝ, IsCompact S → S ⊆ Set.Ioi (0:ℝ) →
      ∃ (c : Profiles) (M0 : ℕ) (δ t κ Ca Cb Cf : ℝ),
        4 ≤ M0 ∧ 0 < δ ∧ 0 < t ∧ 0 < κ ∧ 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cf ∧
        (∀ q < n+1, ∀ a ∈ S, c q a = b q a) ∧
        (∀ M j : ℕ, M0 ≤ M → (j:ℝ)/(M:ℝ) ∈ S →
          ∃ L : ℕ, 2 ≤ L ∧ δ*(M:ℝ) ≤ L ∧
            Nonempty (FullWindowAnalyticData c M j L n t κ Ca Cb Cf))) :
    FiniteRate b (n+1) := by
  intro S hS hpos
  obtain ⟨c,M0,δ,t,κ,Ca,Cb,Cf,hM0,hδ,ht,hκ,hCa,hCb,hCf,hAgree,hWindow⟩ :=
    hWindows S hS hpos
  obtain ⟨C,hC,hbound⟩ := compact_uniform_full_transfer b c S hpos n M0 hM0
    δ t κ Ca Cb Cf hδ ht hκ hCa hCb hCf hAgree hWindow
  exact ⟨C,hC,M0,hM0,hbound⟩

end UniformLanczos.M12FullWindowUniformAssembly
#print axioms UniformLanczos.M12FullWindowUniformAssembly.transfer_literal_full_window
#print axioms UniformLanczos.M12FullWindowUniformAssembly.compact_uniform_full_transfer
#print axioms UniformLanczos.M12FullWindowUniformAssembly.finite_rate_from_full_windows
