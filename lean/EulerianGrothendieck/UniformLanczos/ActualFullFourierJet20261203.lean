import UniformLanczos.ActualGaussianPolynomialTruncation20261203
import UniformLanczos.ActualGaussianJetAssembly20261203
import UniformLanczos.ActualFourierOuterAllOrders20261203

noncomputable section
open Complex Polynomial Finset MeasureTheory Set Filter
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203
open EulerianBridge.Saddle.ActualGaussianPolynomialTruncation20261203
open EulerianBridge.Saddle.ActualGaussianJetAssembly20261203
open EulerianBridge.Saddle.ActualFourierOuterAllOrders20261203
open EulerianBridge.Saddle.AllOrder20261127
namespace EulerianBridge.Saddle.ActualFullFourierJet20261203

theorem jet_integrable (s : ℝ) (N L r J : ℕ) (e : ℂ) :
    Integrable (integrandJet s N L r J e) := by
  unfold integrandJet
  exact integrable_finset_sum _ (fun j _ =>
    (weighted_coefficient_integrable s N L r j).mul_const _)

theorem weighted_majorant_integrable (c : ℝ) (hc : 0<c) (r d : ℕ) :
    Integrable (fun z : ℝ => |z|^r*gaussianMajorant c d z) := by
  have H := (integrable_poly_gauss hc (r+d)).const_mul (2:ℝ)
  refine H.mono' (by unfold gaussianMajorant; fun_prop) (Eventually.of_forall fun z => ?_)
  have hz : 0≤|z|^r*gaussianMajorant c d z :=
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (gaussianMajorant_nonneg _ _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hz]
  have h1 : 1≤1+z^2 := by nlinarith [sq_nonneg z]
  have h2 : z^(2*d)≤(1+z^2)^d := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
  have h3 : 1+z^(2*d)≤2*(1+z^2)^d := by
    linarith [one_le_pow₀ h1 (n:=d)]
  have h4 : |z|^r≤(1+z^2)^r :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_one_add_sq z) _
  unfold gaussianMajorant
  calc
    _ = (|z|^r*(1+z^(2*d)))*Real.exp (-c*z^2) := by ring
    _ ≤ ((1+z^2)^r*(2*(1+z^2)^d))*Real.exp (-c*z^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h4 h3 (by
        have h : 0≤z^(2*d) := by rw [pow_mul]; positivity
        linarith) (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [pow_add]; ring

theorem inner_full_jet_error {σ : ℝ} (hσ : 0≤σ) (N r J : ℕ)
    (hJ : N*(N+1)<J) :
    ∃ δ C : ℝ, 0<δ ∧ δ≤1 ∧ 0≤C ∧ ∀ (s e : ℝ) (M : ℕ),
      |s|≤σ → 0<e → (M:ℝ)*e^2=1 →
      ‖∫ z in {z : ℝ | |e*z|≤δ},
          (((z:ℂ)*I)^r*χ s (e*z)^M-integrandJet s N (N+1) r J (e:ℂ) z)‖≤
        C*e^(N+1) := by
  obtain ⟨c,δ,D,hc,hδ,hD,hδ1,h⟩ := inner_actual_polynomial_error hσ N
  let d := 3*(N+1)+(N+3)
  let g : ℝ → ℝ := fun z => |z|^r*gaussianMajorant c d z
  have hg : Integrable g := weighted_majorant_integrable c hc r d
  have hg0 : ∀ z,0≤g z := fun z =>
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (gaussianMajorant_nonneg _ _ _)
  refine ⟨δ,D*(∫ z : ℝ,g z),hδ,hδ1,mul_nonneg hD (integral_nonneg hg0),?_⟩
  intro s e M hs he hMe
  let S : Set ℝ := {z | |e*z|≤δ}
  let f : ℝ → ℂ := fun z => ((z:ℂ)*I)^r*χ s (e*z)^M-
    integrandJet s N (N+1) r J (e:ℂ) z
  have hS : MeasurableSet S := measurableSet_le
    (continuous_const.mul continuous_id).abs.measurable measurable_const
  have hb : ∀ z, ‖S.indicator f z‖≤(D*e^(N+1))*g z := by
    intro z
    by_cases hz : z∈S
    · rw [Set.indicator_of_mem hz]
      dsimp [f]
      rw [full_jet_eval s z N (N+1) r J (e:ℂ) hJ]
      have hG : (Real.exp (-(κ 2 s*z^2)/2):ℂ)=Complex.exp (-((κ 2 s*z^2/2:ℝ):ℂ)) := by
        rw [← Complex.ofReal_neg,← Complex.ofReal_exp]
        congr 2 <;> ring
      rw [hG,mul_assoc,← mul_sub,norm_mul,norm_pow,norm_uI]
      calc
        _ ≤ |z|^r*(D*e^(N+1)*gaussianMajorant c d z) :=
          mul_le_mul_of_nonneg_left (h s e z M hs he hMe hz) (by positivity)
        _ = _ := by dsimp [g]; ring
    · rw [Set.indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (by positivity) (hg0 z)
  change ‖∫ z in S,f z‖≤_
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z : ℝ,(D*e^(N+1))*g z :=
      norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul]; ring

theorem integral_truncation_error {σ : ℝ} (hσ : 0≤σ) (N L r K T : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ s e : ℝ, |s|≤σ → 0≤e → e≤1 →
      ‖(∫ z : ℝ,integrandJet s N L r (K+T) (e:ℂ) z)-
        ∫ z : ℝ,integrandJet s N L r K (e:ℂ) z‖≤C*e^K := by
  obtain ⟨c,D,hc,hD,h⟩ := jet_truncation_error hσ N L r K T
  let g := gaussianMajorant c (r+(K+T)+2*L)
  have hg : Integrable g := gaussianMajorant_integrable c hc _
  refine ⟨D*(∫ z : ℝ,g z),mul_nonneg hD (integral_nonneg (gaussianMajorant_nonneg _ _)),?_⟩
  intro s e hs he he1
  rw [← integral_sub (jet_integrable s N L r (K+T) (e:ℂ))
    (jet_integrable s N L r K (e:ℂ))]
  calc
    _ ≤ ∫ z : ℝ,(D*e^K)*g z := norm_integral_le_of_norm_le (hg.const_mul _)
      (Eventually.of_forall fun z => h s e z hs he he1)
    _ = _ := by rw [integral_const_mul]; ring

/-- Full uniform Fourier expansion, at any even error order. All
polynomial, inner analytic and outer estimates are supplied by prior
literal theorems, not by hypotheses on the desired asymptotic. -/
theorem uniform_full_fourier_jet {σ : ℝ} (hσ : 0≤σ) (K r : ℕ) (hr : r≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s e : ℝ) (M : ℕ), |s|≤σ → 4≤M →
      0<e → (M:ℝ)*e^2=1 →
      ‖Ir s M e r-(Real.sqrt (2*Real.pi/κ 2 s):ℂ)*
        normalizedJet s (2*K+1) (2*K+2) r (2*K+2) (e:ℂ)‖≤C*e^(2*K+2) := by
  let N := 2*K+1
  let L := N+1
  let J := L+N*L
  have hJ : N*(N+1)<J := by dsimp [J,L]; omega
  obtain ⟨δ,C₀,hδ,hδ1,hC₀,hinner⟩ := inner_full_jet_error hσ N r J hJ
  obtain ⟨C₁,hC₁,houter⟩ := actual_fourier_outer_all_orders hσ hδ hδ1 (K+1) r hr
  obtain ⟨C₂,hC₂,hgauss⟩ := jet_outer_all_orders hσ hδ N L r J (K+1)
  obtain ⟨C₃,hC₃,htrunc⟩ := integral_truncation_error hσ N L r L (N*L)
  refine ⟨C₀+C₁+C₂+C₃,by linarith,?_⟩
  intro s e M hs hM he hMe
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he1 : e≤1 := by
    by_contra! h
    have hh : 1<e^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  let f : ℝ → ℂ := fun z => ((z:ℂ)*I)^r*χ s (e*z)^M
  let g := integrandJet s N L r J (e:ℂ)
  let t := integrandJet s N L r L (e:ℂ)
  let S : Set ℝ := {z | |e*z|≤δ}
  let T : Set ℝ := {z | δ < |e*z|}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_const.mul continuous_id).abs.measurable measurable_const
  have hST : Sᶜ=T := by ext z; simp [S,T,not_le]
  have hf : Integrable f := integrable_Ir he he1 hMe hr (by omega) s
  have hg : Integrable g := jet_integrable s N L r J (e:ℂ)
  have ht : Integrable t := jet_integrable s N L r L (e:ℂ)
  have hfs := integral_add_compl hS hf
  have hgs := integral_add_compl hS hg
  rw [hST] at hfs hgs
  have h0 : ‖(∫ z in S,f z)-∫ z in S,g z‖≤C₀*e^L := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    exact hinner s e M hs he hMe
  have h1 : ‖∫ z in T,f z‖≤C₁*e^L := by
    simpa only [L,N, Nat.mul_add, Nat.mul_one] using houter s e M hs hM he hMe
  have h2 : ‖∫ z in T,g z‖≤C₂*e^L := by
    simpa only [L,N,Nat.mul_add,Nat.mul_one] using hgauss s e hs he he1
  have h3 : ‖(∫ z : ℝ,g z)-∫ z : ℝ,t z‖≤C₃*e^L := htrunc s e hs he.le he1
  have hfull : ‖(∫ z : ℝ,f z)-∫ z : ℝ,g z‖≤(C₀+C₁+C₂)*e^L := by
    rw [← hfs,← hgs]
    rw [show (∫ z in S,f z)+(∫ z in T,f z)-((∫ z in S,g z)+(∫ z in T,g z))=
      ((∫ z in S,f z)-(∫ z in S,g z))+
        ((∫ z in T,f z)-(∫ z in T,g z)) by ring]
    calc
      _ ≤ ‖(∫ z in S,f z)-(∫ z in S,g z)‖+‖(∫ z in T,f z)-(∫ z in T,g z)‖ :=
        norm_add_le _ _
      _ ≤ C₀*e^L+(C₁*e^L+C₂*e^L) :=
        add_le_add h0 ((norm_sub_le _ _).trans (add_le_add h1 h2))
      _ = _ := by ring
  have hmain : ‖(∫ z : ℝ,f z)-∫ z : ℝ,t z‖≤(C₀+C₁+C₂+C₃)*e^L := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ z : ℝ,g z) _).trans
      (by nlinarith [hfull,h3])
  have hj := jet_integral s N L r L (e:ℂ)
  change (∫ z : ℝ,t z)=_ at hj
  rw [hj] at hmain
  change ‖Ir s M e r-(Real.sqrt (2*Real.pi/κ 2 s):ℂ)*
      normalizedJet s N L r L (e:ℂ)‖≤_ at hmain
  exact hmain

end EulerianBridge.Saddle.ActualFullFourierJet20261203
#print axioms EulerianBridge.Saddle.ActualFullFourierJet20261203.jet_integrable
#print axioms EulerianBridge.Saddle.ActualFullFourierJet20261203.weighted_majorant_integrable
#print axioms EulerianBridge.Saddle.ActualFullFourierJet20261203.inner_full_jet_error
#print axioms EulerianBridge.Saddle.ActualFullFourierJet20261203.integral_truncation_error
#print axioms EulerianBridge.Saddle.ActualFullFourierJet20261203.uniform_full_fourier_jet
