import UniformLanczos.ActualRestrictedRange20261202
import UniformLanczos.ActualUniformTwoTails20261202

noncomputable section
open Set
open UniformLanczos.ActualPotentialGap20261202
open UniformLanczos.ActualRestrictedRange20261202
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.ActualLegendreTails20261202
open UniformLanczos.ActualTailAbsorption20261129
namespace UniformLanczos.ActualDirectTwoTails20261202

/-- Direct first-tail estimate; neither LL_13_4 nor a Jacobi window
is a premise. The growth rate of the polynomial is absorbed by the
arbitrarily large density gap near the endpoint. -/
theorem direct_first_exponential {t₁ t₂ : ℝ} (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ s c : ℝ, 0<s ∧ s<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ hM : 4≤M,tailMass M (actualPoly M hM k) s≤Real.exp (-c*(M:ℝ)) := by
  let K := t₂*Real.log 4096+Real.log 8+1
  have hlog : 0≤Real.log (4096:ℝ) := Real.log_nonneg (by norm_num)
  have hlog8 : 0≤Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  have ht₂0 : 0 ≤ t₂ := ht₁.le.trans ht₂
  have hK : 0≤K := by
    dsimp [K]
    linarith [mul_nonneg ht₂0 hlog]
  obtain ⟨s,hs,hsb,H,hH,h⟩ := arbitrary_density_ratio K hK
  refine ⟨s,1,by linarith,hsb,by norm_num,H,hH,?_⟩
  intro M k hM hk hM4
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hk' := (div_le_iff₀ hm).mp hk.2
  apply (direct_first_tail_bound M k hM4 hs hsb (h M hM)).trans
  have hp : (4096:ℝ)^k=Real.exp ((k:ℝ)*Real.log 4096) := by
    rw [mul_comm (k:ℝ),Real.exp_mul,Real.exp_log (by norm_num : 0<(4096:ℝ)),Real.rpow_natCast]
  rw [hp,← Real.exp_log (by norm_num : 0<(8:ℝ)),← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [K]
  have ha := mul_le_mul_of_nonneg_right hk' hlog
  have hb := mul_le_mul_of_nonneg_right hm1 hlog8
  nlinarith

theorem direct_two_tails_exponential {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ r c : ℝ, 0<r ∧ r<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ hM : 4≤M,
          tailMass M (actualPoly M hM k) r≤Real.exp (-c*(M:ℝ)) ∧
          weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r≤
            2*((k:ℝ)+1)^2*Real.exp (-c*(M:ℝ)) := by
  obtain ⟨s,c,hs,hsb,hc,L,hL,hF⟩ :=
    direct_first_exponential (show 0<t₁/2 by linarith) (show t₁/2≤t₂ by linarith)
  let r := (s+1/2)/2
  have hsr : s<r := by dsimp [r]; linarith
  have hr : r<1/2 := by dsimp [r]; linarith
  obtain ⟨H,hHL,hH4,hH⟩ := uniform_scale_previous ht₁ hsr L
  refine ⟨r,c,hs.trans hsr,hr,hc,H,hH4,?_⟩
  intro M k hM hk hM4
  obtain ⟨hscale,hk',hprev⟩ := hH M k hM hk
  have hp := hF M k (hHL.trans hM) hk' hM4
  have hq := hF M (k-1) (hHL.trans hM) hprev hM4
  exact ⟨(tailMass_mono M hM4 _ (actualPoly_continuous M hM4 k) hsr.le).trans hp,
    actual_weighted_tail M k hM4 hs hsr hr hscale hp hq⟩

theorem direct_two_tails_all_orders {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ r c : ℝ, 0<r ∧ r<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ (hM : 4≤M) (N : ℕ),
          tailMass M (actualPoly M hM k) r≤
            ((N.factorial:ℝ)/c^N)/(M:ℝ)^N ∧
          weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r≤
            (2*(t₂+1)^2*((N+2).factorial:ℝ)/c^(N+2))/(M:ℝ)^N := by
  obtain ⟨r,c,hr,hrb,hc,H,hH,h⟩ := direct_two_tails_exponential ht₁ ht₂
  refine ⟨r,c,hr,hrb,hc,H,hH,?_⟩
  intro M k hM hk hM4 N
  obtain ⟨hp,hq⟩ := h M k hM hk hM4
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  constructor
  · exact hp.trans (by simpa only [neg_mul,mul_pow,div_div] using exp_inverse_power c (M:ℝ) hc hm N)
  · exact hq.trans (by simpa only [neg_mul] using
      uniform_tail_polynomial_factor c t₂ hc (by linarith) M k N (by omega) hk.2)

end UniformLanczos.ActualDirectTwoTails20261202
#print axioms UniformLanczos.ActualDirectTwoTails20261202.direct_first_exponential
#print axioms UniformLanczos.ActualDirectTwoTails20261202.direct_two_tails_exponential
#print axioms UniformLanczos.ActualDirectTwoTails20261202.direct_two_tails_all_orders
