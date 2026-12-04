import UniformLanczos.ActualGaussianExactTruncation20261203
import Bridge.Saddle.GaussianOuterTail20261129

noncomputable section
open Complex Polynomial Finset MeasureTheory Set Filter
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.AllOrder20261127
open EulerianBridge.Saddle.GaussianOuterTail20261129
namespace EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203

theorem raw_coeff_continuous (N j : ℕ) :
    Continuous (fun s : ℝ => (rawPhase s N).coeff j) := by
  simp_rw [raw_coefficient]
  by_cases hj : j<N+1
  · by_cases hz : j=0
    · simp only [if_pos hj,if_pos hz]
      exact continuous_const
    · simp only [if_pos hj,if_neg hz,ac_eq]
      exact Complex.continuous_ofReal.comp ((continuous_κ _).div_const _)
  · simp only [if_neg hj]
    exact continuous_const

theorem raw_power_coeff_continuous (N m j : ℕ) :
    Continuous (fun s : ℝ => ((rawPhase s N)^m).coeff j) := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero]
    exact continuous_const
  | succ m ih =>
    simp_rw [pow_succ,Polynomial.coeff_mul]
    exact continuous_finset_sum _ (fun a _ =>
      (ih a.1).mul (raw_coeff_continuous N a.2))

/-- Uniform Gaussian domination of every integrated coefficient in a
finite index range, using compactness only for the literal cumulants. -/
theorem weighted_coeff_uniform {σ : ℝ} (hσ : 0≤σ) (N L r J : ℕ) :
    ∃ c D : ℝ, 0<c ∧ 0≤D ∧ ∀ s z : ℝ, |s|≤σ → ∀ j<J,
      ‖weightedCoeff s N L r j z‖≤D*gaussianMajorant c (r+J+2*L) z := by
  obtain ⟨c0,hc0,hκ⟩ := exists_κ_two_lower σ
  let F : ℝ → ℝ := fun s => ∑ j ∈ range J, ∑ m ∈ range L,
    ‖(m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j‖
  have hF : Continuous F := continuous_finset_sum _ (fun j _ =>
    continuous_finset_sum _ (fun m _ =>
      (continuous_const.mul (raw_power_coeff_continuous N m j)).norm))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=-σ) (b:=σ)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨c0/2,|D|,by positivity,abs_nonneg _,?_⟩
  intro s z hs j hj
  let d := r+J+2*L
  have hF0 : 0≤F s := by
    apply Finset.sum_nonneg
    intro i hi
    exact Finset.sum_nonneg (fun m hm => norm_nonneg _)
  have hFbound : F s≤|D| := by
    have h := hD s (abs_le.mp hs)
    rw [Real.norm_eq_abs,abs_of_nonneg hF0] at h
    exact h.trans (le_abs_self _)
  have hpow (n : ℕ) (hn : n≤d) : |z|^n≤1+z^(2*d) := by
    by_cases h : |z|≤1
    · have hp := pow_le_one₀ (abs_nonneg z) h (n:=n)
      have hn0 : 0≤z^(2*d) := by rw [pow_mul]; positivity
      linarith
    · have hp := pow_le_pow_right₀ (le_of_not_ge h) (show n≤2*d by omega)
      rw [show |z|^(2*d)=z^(2*d) by rw [pow_mul,pow_mul,sq_abs]] at hp
      linarith
  have hg : Real.exp (-(κ 2 s*z^2)/2)≤Real.exp (-(c0/2)*z^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hκ s hs) (sq_nonneg z)]
  rw [weighted_coeff_sum]
  calc
    _ ≤ ∑ m ∈ range L, ‖((m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j)*
        (((z:ℂ)*I)^(r+j+2*m)*(Real.exp (-(κ 2 s*z^2)/2):ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ range L, ‖(m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j‖*
        gaussianMajorant (c0/2) d z := by
      apply Finset.sum_le_sum
      intro m hm
      have hn : ‖((z:ℂ)*I)^(r+j+2*m)*(Real.exp (-(κ 2 s*z^2)/2):ℂ)‖ =
          |z|^(r+j+2*m)*Real.exp (-(κ 2 s*z^2)/2) := by
        rw [norm_mul,norm_pow,norm_uI,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      rw [norm_mul,hn]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold gaussianMajorant
      exact mul_le_mul (hpow _ (by dsimp [d]; have := mem_range.mp hm; omega)) hg
        (Real.exp_nonneg _) (by
          have h : 0≤z^(2*d) := by rw [pow_mul]; positivity
          linarith)
    _ = (∑ m ∈ range L, ‖(m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff j‖)*
        gaussianMajorant (c0/2) d z := by rw [Finset.sum_mul]
    _ ≤ F s*gaussianMajorant (c0/2) d z := by
      apply mul_le_mul_of_nonneg_right _ (gaussianMajorant_nonneg _ _ _)
      unfold F
      exact Finset.single_le_sum (f := fun i => ∑ m ∈ range L,
        ‖(m.factorial:ℂ)⁻¹*((rawPhase s N)^m).coeff i‖)
        (fun i _ => Finset.sum_nonneg (fun m _ => norm_nonneg _)) (mem_range.mpr hj)
    _ ≤ _ := mul_le_mul_of_nonneg_right hFbound (gaussianMajorant_nonneg _ _ _)

theorem jet_uniform_bound {σ : ℝ} (hσ : 0≤σ) (N L r J : ℕ) :
    ∃ c D : ℝ, 0<c ∧ 0≤D ∧ ∀ s e z : ℝ, |s|≤σ → 0≤e → e≤1 →
      ‖integrandJet s N L r J (e:ℂ) z‖≤D*gaussianMajorant c (r+J+2*L) z := by
  obtain ⟨c,D,hc,hD,h⟩ := weighted_coeff_uniform hσ N L r J
  refine ⟨c,(J:ℝ)*D,hc,by positivity,?_⟩
  intro s e z hs he he1
  unfold integrandJet
  calc
    _ ≤ ∑ j ∈ range J, ‖weightedCoeff s N L r j z*(e:ℂ)^j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range J,D*gaussianMajorant c (r+J+2*L) z := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
      have hp : e^j≤1 := pow_le_one₀ he he1
      calc
        _ ≤ ‖weightedCoeff s N L r j z‖*1 :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact h s z hs j (mem_range.mp hj)
    _ = _ := by simp; ring

/-- The entire finite coefficient jet has an outer Gaussian tail of any
algebraic order, uniformly in the compact tilt interval. -/
theorem jet_outer_all_orders {σ δ : ℝ} (hσ : 0≤σ) (hδ : 0<δ)
    (N L r J P : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ s e : ℝ, |s|≤σ → 0<e → e≤1 →
      ‖∫ z in {z : ℝ | δ < |e*z|},integrandJet s N L r J (e:ℂ) z‖≤C*e^(2*P) := by
  obtain ⟨c,D,hc,hD,h⟩ := jet_uniform_bound hσ N L r J
  let d := r+J+2*L
  let g := gaussianMajorant c d
  have hg : Integrable g := gaussianMajorant_integrable c hc d
  have hg0 : ∀ z,0≤g z := gaussianMajorant_nonneg c d
  let C := (∫ z : ℝ,z^(2*P)*g z)/δ^(2*P)
  have hC : 0≤C := by
    dsimp [C]
    apply div_nonneg _ (by positivity)
    exact integral_nonneg (fun z => mul_nonneg (by rw [pow_mul]; positivity) (hg0 z))
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro s e hs he he1
  let S : Set ℝ := {z | δ < |e*z|}
  let T : Set ℝ := {z | δ/e≤|z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_const.mul continuous_id).abs.measurable
  have hT : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  let f := integrandJet s N L r J (e:ℂ)
  have hb : ∀ z, ‖S.indicator f z‖≤T.indicator (fun z => D*g z) z := by
    intro z
    by_cases hz : z∈S
    · have ht : z∈T := by
        change δ/e≤|z|
        apply (div_le_iff₀ he).2
        change δ < |e*z| at hz
        rw [abs_mul,abs_of_pos he] at hz
        linarith
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem ht]
      exact h s e z hs he.le he1
    · rw [Set.indicator_of_notMem hz,norm_zero]
      by_cases ht : z∈T
      · rw [Set.indicator_of_mem ht]
        exact mul_nonneg hD (hg0 z)
      · rw [Set.indicator_of_notMem ht]
  change ‖∫ z in S,f z‖≤_
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z : ℝ,T.indicator (fun z => D*g z) z :=
      norm_integral_le_of_norm_le ((hg.const_mul D).indicator hT) (Eventually.of_forall hb)
    _ = D*(∫ z in T,g z) := by rw [integral_indicator hT,integral_const_mul]
    _ ≤ D*(C*e^(2*P)) := mul_le_mul_of_nonneg_left
      (rescaled_outer_tail c hc d P δ e hδ he) hD
    _ = _ := by ring

end EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203
#print axioms EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203.raw_coeff_continuous
#print axioms EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203.raw_power_coeff_continuous
#print axioms EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203.weighted_coeff_uniform
#print axioms EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203.jet_uniform_bound
#print axioms EulerianBridge.Saddle.ActualGaussianUniformEnvelope20261203.jet_outer_all_orders
