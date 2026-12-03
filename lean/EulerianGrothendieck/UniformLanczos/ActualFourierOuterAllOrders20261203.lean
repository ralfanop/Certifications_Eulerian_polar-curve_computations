import Bridge.Saddle.IrExp
import UniformLanczos.ActualTailAbsorption20261129

noncomputable section
open Complex Set MeasureTheory Filter
namespace EulerianBridge.Saddle.ActualFourierOuterAllOrders20261203

theorem geometric_scaled_all_orders {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (M : ℕ) (e : ℝ), 4≤M → 0<e →
      (M:ℝ)*e^2=1 → ρ^(M-4)*(M:ℝ)*e⁻¹≤C*e^(2*N) := by
  obtain ⟨B,hB⟩ := bounded_pow_mul_geom hρ.le hρ1 (N+2)
  have hB0 : 0≤B := (by positivity : 0≤((1:ℕ):ℝ)^(N+2)*ρ^1).trans (hB 1)
  refine ⟨B/ρ^4,by positivity,?_⟩
  intro M e hM he hMe
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he1 : e≤1 := by
    by_contra! h
    have hh : 1<e^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  have hei : e⁻¹=(M:ℝ)*e := by
    apply (inv_eq_iff_eq_inv).2
    field_simp
    nlinarith
  have hρM : ρ^(M-4)=ρ^M/ρ^4 := by
    rw [eq_div_iff (by positivity),← pow_add]
    congr 1
    omega
  have hpow : (M:ℝ)^N*e^(2*N)=1 := by
    rw [pow_mul,← mul_pow,hMe,one_pow]
  have hbound : (M:ℝ)^(N+2)*ρ^M≤B := hB M
  calc
    _ = ρ^M/ρ^4*((M:ℝ)^2*e) := by rw [hρM,hei]; ring
    _ ≤ ρ^M/ρ^4*(M:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 (sq_nonneg (M:ℝ))
    _ = (((M:ℝ)^(N+2)*ρ^M)/ρ^4)*e^(2*N) := by
      rw [pow_add]
      calc
        _ = (ρ^M/ρ^4*(M:ℝ)^2)*1 := by ring
        _ = _ := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbound (by positivity))
      (pow_nonneg he.le _)

theorem actual_fourier_outer_all_orders {σ δ : ℝ} (hσ : 0≤σ)
    (hδ : 0<δ) (hδ1 : δ≤1) (N r : ℕ) (hr : r≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ (s e : ℝ) (M : ℕ), |s|≤σ → 4≤M →
      0<e → (M:ℝ)*e^2=1 →
      ‖∫ z in {z : ℝ | δ < |e*z|}, ((z:ℂ)*I)^r*χ s (e*z)^M‖ ≤ C*e^(2*N) := by
  obtain ⟨ρ,hρ0,hρ1,hρ⟩ := exists_rho hσ hδ hδ1
  have hρp : 0<ρ := by linarith
  obtain ⟨D,hD,hgeom⟩ := geometric_scaled_all_orders hρp hρ1 N
  let K : ℝ := 32*Real.exp (σ/2)^4
  refine ⟨K*Real.pi*D,by dsimp [K]; positivity,?_⟩
  intro s e M hs hM he hMe
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he1 : e≤1 := by
    by_contra! h
    have hh : 1<e^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  let S : Set ℝ := {z | δ < |e*z|}
  let f : ℝ → ℂ := fun z => ((z:ℂ)*I)^r*χ s (e*z)^M
  let A : ℝ := ρ^(M-4)*(M:ℝ)*K
  have hA : 0≤A := by dsimp [A,K]; positivity
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_const.mul continuous_id).abs.measurable
  have hpt : ∀ z, ‖S.indicator f z‖≤A*(1+(e*z)^2)⁻¹ := by
    intro z
    by_cases hz : z∈S
    · rw [Set.indicator_of_mem hz]
      have hzz : δ≤|e*z| := le_of_lt hz
      have hb := pt_outer_f hρ hρp.le hs hM he he1 hMe hr hzz
      dsimp [f,A,K]
      convert hb using 1 <;> ring
    · rw [Set.indicator_of_notMem hz,norm_zero]
      exact mul_nonneg hA (by positivity)
  change ‖∫ z in S,f z‖≤_
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z : ℝ,A*(1+(e*z)^2)⁻¹ :=
      norm_integral_le_of_norm_le ((integrable_inv_scaled he.ne').const_mul A)
        (Eventually.of_forall hpt)
    _ = K*Real.pi*(ρ^(M-4)*(M:ℝ)*e⁻¹) := by
      rw [integral_const_mul,integral_inv_scaled he]
      dsimp [A]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (hgeom M e hM he hMe)
        (show 0≤K*Real.pi by dsimp [K]; positivity)
      convert h using 1 <;> ring

end EulerianBridge.Saddle.ActualFourierOuterAllOrders20261203
#print axioms EulerianBridge.Saddle.ActualFourierOuterAllOrders20261203.geometric_scaled_all_orders
#print axioms EulerianBridge.Saddle.ActualFourierOuterAllOrders20261203.actual_fourier_outer_all_orders
