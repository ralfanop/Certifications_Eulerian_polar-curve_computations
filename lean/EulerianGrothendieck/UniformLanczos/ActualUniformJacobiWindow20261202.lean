import UniformLanczos.ActualOrthonormalRecurrence20261202
import UniformLanczos.AnalyticalTailBounds
import UniformLanczos.Lemma513BondWindow
import UniformLanczos.ActualTailAbsorption20261129

noncomputable section
open Set
open UniformLanczos.Theorem59
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.AnalyticalTailBounds
open UniformLanczos.ActualOrthonormalRecurrence20261202
open UniformLanczos.ActualTailAbsorption20261129
namespace UniformLanczos.ActualUniformJacobiWindow20261202

/-- A single proportional window size works eventually for every central
index in the prescribed positive compact interval. -/
theorem eventual_window {t : ℝ} (ht : 0<t) (L : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → t≤(k:ℝ)/(M:ℝ) →
        2≤δ*(M:ℝ) ∧ L + (Nat.floor (δ*(M:ℝ))) + 1≤k ∧
        ((Nat.floor (δ*(M:ℝ))):ℝ) + 1≤(t/2)*(M:ℝ) ∧
        (∀ m : ℕ, k ≤ m + Nat.floor (δ * (M : ℝ)) + 1 → 0 < m) := by
  let δ : ℝ := t/4
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (((L:ℝ)+2)/δ)
  refine ⟨δ,hd,max H 4,le_max_right _ _,?_⟩
  intro M k hM hk
  have hM4 : 4≤M := (le_max_right H 4).trans hM
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hHM : (H:ℝ)≤M := by exact_mod_cast ((le_max_left H 4).trans hM)
  have hlarge : (L:ℝ)+2<δ*(M:ℝ) := by
    have h := (div_lt_iff₀ hd).mp (hH.trans_le hHM)
    linarith
  have hk' := (le_div_iff₀ hm).mp hk
  have hfl : ((Nat.floor (δ*(M:ℝ))):ℝ)≤δ*(M:ℝ) := Nat.floor_le (by positivity)
  have hδt : t=4*δ := by dsimp [δ]; ring
  rw [hδt] at hk'
  have hidx : L + (Nat.floor (δ*(M:ℝ))) + 1≤k := by
    have h : (L:ℝ)+((Nat.floor (δ*(M:ℝ))):ℝ) + 1≤(k:ℝ) := by linarith
    exact_mod_cast h
  refine ⟨by linarith,hidx,?_,?_⟩
  · rw [hδt]
    linarith
  · intro m hm'
    have hkr : ((Nat.floor (δ*(M:ℝ))):ℝ)+2≤(k:ℝ) := by linarith
    have hkn : (Nat.floor (δ*(M:ℝ))) + 2≤k := by exact_mod_cast hkr
    omega

/-- First exponential tail for the actual B-spline orthonormal family.
The only non-elementary external premise left here is LL_13_4. -/
theorem actual_first_exponential (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ s c : ℝ, 0<s ∧ s<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ hM : 4≤M,
          tailMass M (actualPoly M hM k) s ≤ Real.exp (-c*(M:ℝ)) := by
  obtain ⟨r₀,hr₀,hr₀b,L,hbond⟩ :=
    UniformLanczos.Lemma513BondWindow.actual_window_bonds hLL ht₁ ht₂
  let s : ℝ := (r₀+1/2)/2
  have hs : 0<s := by dsimp [s]; linarith
  have hsr : r₀<s := by dsimp [s]; linarith
  have hsb : s<1/2 := by dsimp [s]; linarith
  obtain ⟨δ,hδ,H,hH,hw⟩ := eventual_window ht₁ L
  have hρ0 : 0<r₀/s := div_pos hr₀ hs
  have hρ1 : r₀/s<1 := (div_lt_one hs).2 hsr
  have hc : 0< -δ*Real.log (r₀/s) := by
    have h := Real.log_neg hρ0 hρ1
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hδ) h
  refine ⟨s,-δ*Real.log (r₀/s),hs,hsb,hc,H,hH,?_⟩
  intro M k hM hk hM4
  obtain ⟨hscale,hidx,hq,hpos⟩ := hw M k hM hk.1
  have hβ : ∀ m : ℕ, k ≤ m + (Nat.floor (δ*(M:ℝ))) + 1 →
      m ≤ k + (Nat.floor (δ*(M:ℝ))) + 1 → 0≤betaM M m := by
    intro m hm _
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m-1,by have := hpos m hm; omega⟩
    exact (actual_beta_pos M hM4 n).le
  have ht := actual_tail_window M hM4 k (Nat.floor (δ*(M:ℝ))) hs
    (hbond k M _ hidx hk hq hβ)
  exact ht.trans (UniformLanczos.Lemma513Tails.geometric_le_exp hρ0 hρ1 hδ hscale).2

theorem actual_first_tail_all_orders (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0<t₁) (ht₂ : t₁≤t₂) :
    ∃ s c : ℝ, 0<s ∧ s<1/2 ∧ 0<c ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M k : ℕ, H≤M → (k:ℝ)/(M:ℝ)∈Icc t₁ t₂ →
        ∀ (hM : 4≤M) (N : ℕ),
          tailMass M (actualPoly M hM k) s ≤
            ((N.factorial:ℝ)/c^N)/(M:ℝ)^N := by
  obtain ⟨s,c,hs,hsb,hc,H,hH,h⟩ := actual_first_exponential hLL ht₁ ht₂
  refine ⟨s,c,hs,hsb,hc,H,hH,?_⟩
  intro M k hM hk hM4 N
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  apply (h M k hM hk hM4).trans
  simpa only [neg_mul,mul_pow,div_div] using exp_inverse_power c (M:ℝ) hc hm N

end UniformLanczos.ActualUniformJacobiWindow20261202
#print axioms UniformLanczos.ActualUniformJacobiWindow20261202.eventual_window
#print axioms UniformLanczos.ActualUniformJacobiWindow20261202.actual_first_exponential
#print axioms UniformLanczos.ActualUniformJacobiWindow20261202.actual_first_tail_all_orders
