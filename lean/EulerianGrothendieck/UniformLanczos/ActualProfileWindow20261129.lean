import UniformLanczos.Rate514ConcreteBridge
import UniformLanczos.Lemma513UniformFirst

noncomputable section
open Set Finset
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.Lemma513UniformFirst
namespace UniformLanczos.ActualProfileWindow20261129

theorem profile_bounds (M : ℕ) (m : ℤ) :
    0 ≤ profileBond M m ∧ profileBond M m ≤ 1/4 := by
  unfold profileBond
  split_ifs with hm
  · by_cases h : 0 < (m.toNat:ℝ)/(M:ℝ)
    · have hz := (UniformLanczos.Profile.ξ_spec h).1
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    · simp [UniformLanczos.Profile.ξ,h]
  · norm_num

theorem profile_strict {M : ℕ} (hM : 0 < M) {m : ℤ} (hm : 0 < m) :
    0 < profileBond M m := by
  have hmN : 0 < m.toNat := by omega
  have hr : 0 < (m.toNat:ℝ)/(M:ℝ) := by positivity
  simp only [profileBond,if_pos hm]
  have hh := (UniformLanczos.Profile.ξ_spec hr).1.1
  linarith

/-- Actual floor window; independent of any operator-certificate premise. -/
theorem proportional_window {t₁ : ℝ} (ht : 0 < t₁) :
    ∃ N : ℕ, ∀ M j : ℕ, N ≤ M → t₁ ≤ (j:ℝ)/(M:ℝ) →
      ∃ L : ℕ, 2 ≤ L ∧ (t₁/16)*(M:ℝ) ≤ (L:ℝ) ∧
      ∀ k ∈ Finset.Icc ((j:ℤ)-L) ((j:ℤ)+L),
        t₁/2 ≤ (k:ℝ)/(M:ℝ) ∧ 0 < profileBond M k := by
  obtain ⟨N,hN⟩ := floor_window_eventually ht 0
  refine ⟨max N 1,?_⟩
  intro M j hM hj
  obtain ⟨hi,hw,hbig⟩ := hN M (le_trans (le_max_left _ _) hM) j hj
  let L := ⌊(t₁/8)*(M:ℝ)⌋₊
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMp : 0 < M := by omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast hMp
  have hfloor : (L:ℝ) ≤ (t₁/8)*(M:ℝ) := Nat.floor_le (by positivity)
  have hfloor2 : (t₁/8)*(M:ℝ) < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hL : 2 ≤ L := by
    by_contra! h
    have hh : (L:ℝ) < 2 := by exact_mod_cast h
    have hh' : (L:ℝ) ≤ 1 := by exact_mod_cast (show L ≤ 1 by omega)
    linarith
  refine ⟨L,hL,by linarith,?_⟩
  intro k hk
  have hk0 := (Finset.mem_Icc.mp hk).1
  have hkr : (j:ℝ)-(L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk0
  have hjr := (le_div_iff₀ hm).mp hj
  have hkl : (t₁/2)*(M:ℝ) ≤ (k:ℝ) := by linarith
  have hkp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hkl
  exact ⟨(le_div_iff₀ hm).2 hkl,profile_strict hMp (by exact_mod_cast hkp)⟩

end UniformLanczos.ActualProfileWindow20261129
#print axioms UniformLanczos.ActualProfileWindow20261129.profile_bounds
#print axioms UniformLanczos.ActualProfileWindow20261129.profile_strict
#print axioms UniformLanczos.ActualProfileWindow20261129.proportional_window
