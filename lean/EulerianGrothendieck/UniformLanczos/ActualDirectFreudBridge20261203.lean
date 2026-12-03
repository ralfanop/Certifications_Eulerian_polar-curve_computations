import UniformLanczos.ActualDirectTwoTails20261202
import UniformLanczos.ActualFreudAllOrders20261201

noncomputable section
open Set MeasureTheory
open EulerianBridge.Saddle
open UniformLanczos.ActualDirectTwoTails20261202
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.ActualDirectFreudBridge20261203

/-- Both adjacent normalized polynomials have the same all-order tail
constant at a common cutoff, independent of the recurrence asymptotics. -/
theorem direct_adjacent_tails {t₁ t₂ : ℝ} (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) (N : ℕ) :
    ∃ r T₁ T₂ : ℝ, 0<r ∧ r<1/2 ∧ 0≤T₁ ∧ 0≤T₂ ∧
      ∃ H : ℕ, 4≤H ∧ ∀ (M k : ℕ), H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ hM : 4≤M,
          tailMass M (actualPoly M hM k) r≤T₁/(M:ℝ)^N ∧
          tailMass M (actualPoly M hM (k-1)) r≤T₁/(M:ℝ)^N ∧
          weightedTail M (actualPoly M hM k) (actualPoly M hM (k-1)) r≤T₂/(M:ℝ)^N := by
  obtain ⟨r,c,hr,hrb,hc,L,hL,h⟩ :=
    direct_two_tails_all_orders (show 0<t₁/2 by linarith) (show t₁/2≤t₂ by linarith)
  obtain ⟨H,hHL,hH4,hscale⟩ :=
    uniform_scale_previous (t₂:=t₂) (s:=0) (r:=r) ht₁ hr L
  refine ⟨r,(N.factorial:ℝ)/c^N,2*(t₂+1)^2*((N+2).factorial:ℝ)/c^(N+2),
    hr,hrb,by positivity,by positivity,H,hH4,?_⟩
  intro M k hM hk hM4
  obtain ⟨_,hk',hprev⟩ := hscale M k hM hk
  obtain ⟨hp,hw⟩ := h M k (hHL.trans hM) hk' hM4 N
  exact ⟨hp,(h M (k-1) (hHL.trans hM) hprev hM4 N).1,hw⟩

/-- All-order Freud residual at the actual bond. Only the approximation
of the literal log derivative and its bounded continuous extension
remain inputs. Neither tail estimate nor LL_13_4 is a premise. -/
theorem uniform_freud_residual_direct {t₁ t₂ : ℝ} (ht₁ : 0<t₁) (ht₂ : t₁≤t₂)
    (N : ℕ) :
    ∃ r T₁ T₂ : ℝ, 0<r ∧ r<1/2 ∧ 0≤T₁ ∧ 0≤T₂ ∧
      ∃ H : ℕ, 4≤H ∧ ∀ M n : ℕ, H≤M →
        (((n:ℝ)+1)/(M:ℝ))∈Icc t₁ t₂ → ∀ (hM : 4≤M)
        (f : ℝ → ℝ) (hf : Continuous f) (A Cf : ℝ), 0≤A → 0≤Cf →
        (∀ x, |x|<r → |f x-deriv (φM M) x|≤A/(M:ℝ)^N) →
        (∀ x, |f x|≤Cf) →
        |(∫ x : ℝ, f x*(actualPoly M hM (n+1) x*actualPoly M hM n x)*gM M x) -
          ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1))|≤
          (A+Cf*T₁+T₂)/(M:ℝ)^N := by
  obtain ⟨r,T₁,T₂,hr,hrb,hT₁,hT₂,H,hH,h⟩ := direct_adjacent_tails ht₁ ht₂ N
  refine ⟨r,T₁,T₂,hr,hrb,hT₁,hT₂,H,hH,?_⟩
  intro M n hM hk hM4 f hf A Cf hA hCf hi hb
  have hk' : ((n+1:ℕ):ℝ)/(M:ℝ)∈Icc t₁ t₂ := by simpa using hk
  obtain ⟨hp,hq,hw⟩ := h M (n+1) hM hk' hM4
  exact actual_freud_residual_order M hM4 n N f hf r A Cf T₁ T₂ hA hCf hi hb
    hp (by simpa using hq) (by simpa using hw)

end UniformLanczos.ActualDirectFreudBridge20261203
#print axioms UniformLanczos.ActualDirectFreudBridge20261203.direct_adjacent_tails
#print axioms UniformLanczos.ActualDirectFreudBridge20261203.uniform_freud_residual_direct
