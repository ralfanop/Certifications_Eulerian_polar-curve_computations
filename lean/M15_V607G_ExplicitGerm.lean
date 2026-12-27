import M15_V607G_LogCoefficients
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Normed

/-! Closed-form coefficients of the actual rational Eulerian germ,
including the leading exceptional coefficient. No unspecified Taylor
sequence is needed for the frequency-independent source constants. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def germRatio (k : ℝ) (n : ℕ) : ℂ := ((n:ℂ)-1)/((n:ℂ)*(k:ℂ))
def germPrefactor (k : ℝ) (n : ℕ) (c : ℂ) : ℂ := (1-2*c)/(4*((n:ℂ)*(k:ℂ))^2)
def germSecondPrefactor (k : ℝ) (n : ℕ) (c : ℂ) : ℂ := (1-4*c)*((n:ℂ)-1)/(8*((n:ℂ)*(k:ℂ))^4)

def germCoefficient (k : ℝ) (n : ℕ) (c : ℂ) (j : ℕ) : ℂ :=
  germPrefactor k n c*(j+1:ℕ)*germRatio k n ^ j+
    if 2 ≤ j then germSecondPrefactor k n c*((j+1).choose 3:ℕ)*germRatio k n ^ (j-2) else 0

theorem germCoefficient_zero (k : ℝ) (n : ℕ) (c : ℂ) :
    germCoefficient k n c 0=inverseFourth k n c := by
  simp [germCoefficient,germPrefactor,inverseFourth]
  ring

theorem germCoefficient_one (k : ℝ) (n : ℕ) (c : ℂ) :
    germCoefficient k n c 1=2*germPrefactor k n c*germRatio k n := by
  unfold germCoefficient
  norm_num only [show ¬ (2:ℕ)≤1 by decide,if_false,add_zero,pow_one,Nat.cast_ofNat]
  ring

theorem germCoefficient_half_zero (k : ℝ) (n : ℕ) : germCoefficient k n (1/2) 0=0 := by
  rw [germCoefficient_zero]
  simp [inverseFourth]

theorem germCoefficient_half_one (k : ℝ) (n : ℕ) : germCoefficient k n (1/2) 1=0 := by
  rw [germCoefficient_one]
  simp [germPrefactor]

theorem germCoefficient_half_two (k : ℝ) (n : ℕ) : germCoefficient k n (1/2) 2=halfBeta k n := by
  norm_num [germCoefficient,germPrefactor,germSecondPrefactor,halfBeta,Nat.choose_self]
  ring

theorem germCoefficient_hasSum {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*germCoefficient k n c j) (potentialGerm k n c u) := by
  let a : ℂ := (n:ℂ)*(k:ℂ)
  let b := germRatio k n
  let A := germPrefactor k n c
  let B := germSecondPrefactor k n c
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hk.ne')
  have hlim : Tendsto (fun u : ℂ => b*u) (𝓝 (0:ℂ)) (𝓝 0) := by
    have hc : Continuous (fun u : ℂ => b*u) := by fun_prop
    simpa using hc.continuousAt.tendsto (x:=0)
  filter_upwards [hlim.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1)] with u hu
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hu).mul_left A
  have h1' : HasSum (fun j : ℕ => u^j*(A*(j+1:ℕ)*b^j)) (A/(1-b*u)^2) := by
    convert h1 using 1
    · funext j
      rw [Nat.choose_one_right,mul_pow]
      ring
    · ring
  let f : ℕ → ℂ := fun j => u^j*(if 2 ≤ j then B*((j+1).choose 3:ℕ)*b^(j-2) else 0)
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hu).mul_left (B*u^2)
  have h2' : HasSum f (B*u^2/(1-b*u)^4) := by
    apply (hasSum_nat_add_iff' 2).mp
    have hz : (∑ j ∈ Finset.range 2, f j)=0 := by simp [f,Finset.sum_range_succ]
    rw [hz,sub_zero]
    convert h2 using 1
    · funext j
      unfold f
      rw [if_pos (by omega),show j+2+1=j+3 by omega,show j+2-2=j by omega,pow_add,mul_pow]
      ring
    · ring
  have h := h1'.add h2'
  have he : potentialGerm k n c u=A/(1-b*u)^2+B*u^2/(1-b*u)^4 := by
    unfold potentialGerm
    have hL : ellGerm k n u=a*(1-b*u) := by
      change a-((n:ℂ)-1)*u=a*(1-(((n:ℂ)-1)/a)*u)
      field_simp [ha]
    rw [hL]
    have hb : 1-b*u ≠ 0 := by
      intro hz
      have he := sub_eq_zero.mp hz
      rw [← he,norm_one] at hu
      exact lt_irrefl _ hu
    unfold A B germPrefactor germSecondPrefactor
    change (1-2*c)/(4*(a*(1-b*u))^2)+(1-4*c)*((n:ℂ)-1)*u^2/(8*(a*(1-b*u))^4)=
      ((1-2*c)/(4*a^2))/(1-b*u)^2+
        ((1-4*c)*((n:ℂ)-1)/(8*a^4))*u^2/(1-b*u)^4
    field_simp [ha,hb] <;> ring
  rw [he]
  convert h using 1
  funext j
  unfold germCoefficient f A B b
  split <;> ring

theorem germCoefficient_unique {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    (a : ℕ → ℂ) (ha : ∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) :
    a=germCoefficient k n c := by
  have h₁ : HasFPowerSeriesAt (potentialGerm k n c) (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa [smul_eq_mul] using ha
  have h₂ : HasFPowerSeriesAt (potentialGerm k n c)
      (FormalMultilinearSeries.ofScalars ℂ (germCoefficient k n c)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa [smul_eq_mul] using germCoefficient_hasSum hk hn c
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ (h₁.eq_formalMultilinearSeries h₂)

theorem germCoefficient_half_two_ne {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 < n) :
    germCoefficient k n (1/2) 2 ≠ 0 := by
  rw [germCoefficient_half_two]
  exact halfBeta_ne hk hn

end M15.Normalized.ComplexGeometry
