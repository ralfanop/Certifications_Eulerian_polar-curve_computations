import UniformLanczos.ActualLegendreTails20261202

noncomputable section
open Set MeasureTheory
open UniformLanczos.Theorem59
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.ActualUniformJacobiWindow20261202
open UniformLanczos.ActualLegendreTails20261202
open UniformLanczos.ActualTailAbsorption20261129
namespace UniformLanczos.ActualUniformTwoTails20261202

theorem actual_two_tails_exponential (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ r c : ℝ, 0<r ∧ r<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ hM : 4≤M,
          tailMass M (actualPoly M hM k) r ≤ Real.exp (-c*(M:ℝ)) ∧
          weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r ≤
            2*((k:ℝ)+1)^2*Real.exp (-c*(M:ℝ)) := by
  obtain ⟨s,c,hs,hsb,hc,L,hL,hF⟩ :=
    actual_first_exponential hLL (show 0<t₁/2 by linarith) (show t₁/2≤t₂ by linarith)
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

theorem actual_two_tails_all_orders (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ r c : ℝ, 0<r ∧ r<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ (hM : 4≤M) (N : ℕ),
          tailMass M (actualPoly M hM k) r ≤
            ((N.factorial:ℝ)/c^N)/(M:ℝ)^N ∧
          weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r ≤
            (2*(t₂+1)^2*((N+2).factorial:ℝ)/c^(N+2))/(M:ℝ)^N := by
  obtain ⟨r,c,hr,hrb,hc,H,hH,h⟩ := actual_two_tails_exponential hLL ht₁ ht₂
  refine ⟨r,c,hr,hrb,hc,H,hH,?_⟩
  intro M k hM hk hM4 N
  obtain ⟨hp,hq⟩ := h M k hM hk hM4
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  constructor
  · exact hp.trans (by simpa only [neg_mul,mul_pow,div_div] using exp_inverse_power c (M:ℝ) hc hm N)
  · exact hq.trans (by simpa only [neg_mul] using
      uniform_tail_polynomial_factor c t₂ hc (by linarith) M k N (by omega) hk.2)

end UniformLanczos.ActualUniformTwoTails20261202
#print axioms UniformLanczos.ActualUniformTwoTails20261202.actual_two_tails_exponential
#print axioms UniformLanczos.ActualUniformTwoTails20261202.actual_two_tails_all_orders
