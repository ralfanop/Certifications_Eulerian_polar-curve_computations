import UniformLanczos.ActualFreudTransfer20261201
import UniformLanczos.M12CombinedWindowCoercivity

noncomputable section
open Finset Set MeasureTheory intervalIntegral
open UniformLanczos.Rate514 UniformLanczos.Rate514Assembly
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Rate514ConcreteResidual
open UniformLanczos.Rate514AveragedKernel UniformLanczos.Rate516Stability
open UniformLanczos.ActualFreudAllOrders20261201 UniformLanczos.Theorem59
open UniformLanczos.ActualFreudTransfer20261201 UniformLanczos.M12CombinedWindowCoercivity
namespace UniformLanczos.M12ActualFullWindowTransfer

/-- Literal recurrence coefficient transfer using the full averaged residual operator. The exact derivative path, residual and locality hypotheses are unchanged. No PSD premise on the isolated kernel. -/
theorem actual_coefficient_transfer_full (M j L n : ℕ) (hM : 0 < M) (hj : 0 < j)
    (b : ℕ → ℝ → ℝ) (F : (ℤ → ℝ) → ℤ → ℝ) (K : ℝ → ℤ → ℤ → ℝ)
    (ε c κ Ca Cb Cf : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hκ : 0 < κ)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hL : 2 ≤ L)
    (hLM : c*(M:ℝ) ≤ L)
    (hA : ∀ k : ℤ, 0 ≤ actualBond M k ∧ actualBond M k ≤ 1/2)
    (hB : ∀ k : ℤ, 0 ≤ higherApprox b (n+1) M k ∧ higherApprox b (n+1) M k ≤ 1/2)
    (hAp : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), 0 < actualBond M k)
    (hBp : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), 0 < higherApprox b (n+1) M k)
    (hCont : ∀ k m : ℤ, Continuous (fun τ : ℝ => K τ k m))
    (hSym : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ, K τ k m = K τ m k)
    (hFull : FullWindowCoercivity (Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L))
      (averageKernel K)
      (fun k : ℤ => (k:ℝ)/((M:ℝ)*actualBond M k*higherApprox b (n+1) M k)) κ)
    (hDecay : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ k m : ℤ,
      |K τ k m| ≤ Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹)
    (hD : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), ∀ τ ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => F (higherPath M j L (higherApprox b (n+1) M) s) k)
        (∑ m ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L), K τ k m *
          higherDifference M j L (higherApprox b (n+1) M) m) τ)
    (hRa : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |Rate514ConcreteResidual.residual F M (actualBond M) k| ≤ Ca/(M:ℝ)^(n+1))
    (hRb : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |Rate514ConcreteResidual.residual F M (higherApprox b (n+1) M) k| ≤ Cb/(M:ℝ)^(n+1))
    (hLocality : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      |F (higherApprox b (n+1) M) k - F (higherHybrid M j L (higherApprox b (n+1) M)) k| ≤
        ∑' m : ℤ, |higherApprox b (n+1) M m -
          higherHybrid M j L (higherApprox b (n+1) M) m| *
            (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹))
    (hSummable : ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
      Summable fun m : ℤ => |higherApprox b (n+1) M m -
          higherHybrid M j L (higherApprox b (n+1) M) m| *
            (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹))
    (hsmall : ε^2*(((n+2:ℕ):ℝ)^2*Cf*Z2) ≤ κ) :
    |Real.sqrt (betaM M j)/(M:ℝ) -
      ∑ q ∈ range (n+1), b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤
      (2*Real.sqrt (2*(Ca+Cb+Cf*Z2)^2*
        (Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹))/(κ))/(M:ℝ)^(n+1) := by
  let W := Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L)
  let a := higherApprox b (n+1) M
  let d := higherDifference M (j:ℤ) L a
  let r := fun k => Rate514ConcreteResidual.residual F M (actualBond M) k - Rate514ConcreteResidual.residual F M (higherHybrid M j L a) k
  let μ := fun k : ℤ => (k:ℝ)/((M:ℝ)*actualBond M k*a k)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have heq : ∀ k ∈ W, r k = (∑ m ∈ W, averageKernel K k m*d m)+μ k*d k :=
    fun k hk => higher_residual_equation M hM j L a F K hAp hBp hCont hD k hk
  have hres := actual_hybrid_residual_bound_order M hM j L (n+1) a F
    hCa hCb hCf hA hB hRa hRb hLocality hSummable
  have h := rate_assembly_full n (j:ℤ) L hL hε hε1 hm hc hLM
    hκ hCf (averageKernel K) d r μ
    (fun k _ m _ => averageKernel_symmetric K hSym k m)
    hFull (averageKernel_decay_order _ K hDecay) heq hsmall hres
  let D := 2*(Ca+Cb+Cf*Z2)^2*(Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹)
  have hz : 0 ≤ Z2 := tsum_nonneg (fun k => by positivity)
  have ho : 0 ≤ Ωε ε := tsum_nonneg (fun k => by positivity)
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hpos : (0:ℝ) < κ := by positivity
  have hid : ((2*Real.sqrt D/(κ))/(M:ℝ)^(n+1))^2 =
      4/(κ)^2*(D/(M:ℝ)^(2*(n+1))) := by
    rw [div_pow,div_pow,mul_pow,Real.sq_sqrt hD0,← pow_mul,show (n+1)*2=2*(n+1) by omega]
    ring
  change d (j:ℤ)^2 ≤ 4/(κ)^2*(D/(M:ℝ)^(2*(n+1))) at h
  rw [← hid,← sq_abs (d (j:ℤ))] at h
  have habs : |d (j:ℤ)| ≤ (2*Real.sqrt D/(κ))/(M:ℝ)^(n+1) := by
    nlinarith [abs_nonneg (d (j:ℤ)),show 0 ≤ (2*Real.sqrt D/(κ))/(M:ℝ)^(n+1) by positivity]
  have hjw : (j:ℤ) ∈ W := by
    simp only [W,Finset.mem_Icc]
    constructor <;> omega
  have hjp : (0:ℤ) < (j:ℤ) := by omega
  unfold d higherDifference at habs
  rw [higherHybrid_on_window M j L a j hjw,actualBond,if_pos hjp,Int.toNat_ofNat] at habs
  simpa [a,higherApprox,D] using habs

end UniformLanczos.M12ActualFullWindowTransfer
#print axioms UniformLanczos.M12ActualFullWindowTransfer.actual_coefficient_transfer_full
