import UniformLanczos.M12SpatialCutoff01
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import UniformLanczos.ActualResolventAssembly20261205

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ActualResolventAssembly20261205
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ResolventPolynomialProducts20261129

namespace UniformLanczos.M12CutoffRecursiveGrowth

def cutoffRec (K : Kernel) (u : ℕ → ℤ → ℝ) : ℕ → Kernel
  | 0 => K
  | q+1 => fun i j => ∑ k : Fin (q+1),
      localAction K (u (k.val+1)) (fun m => cutoffRec K u (q-k.val) m j) i
termination_by q => q
decreasing_by omega

def cutoffJet (b : Profiles) (a : ℝ) (z : ℂ) (Q R : ℕ) : ℕ → Kernel :=
  cutoffRec (frozenKernel (b 0 a) z) (fun k m => (cutBond b a Q R m).coeff k)

theorem cutoff_coefficient_bound (b : Profiles) (a : ℝ) (Q R k : ℕ)
    (hk : k≤Q) (m : ℤ) :
    |(cutBond b a Q R m).coeff k|≤bondMajorant b a k*W m^k := by
  by_cases h0 : k=0
  · subst k
    rw [cutoff_frozen_coefficient,← bond_zero b a m]
    exact actual_bond_polynomial_bound b a 0 m
  · rw [cutoff_positive_coefficient b a Q R k m (Nat.pos_of_ne_zero h0) hk]
    by_cases hm : |(m:ℝ)|≤(R:ℝ)
    · rw [if_pos hm]
      exact actual_bond_polynomial_bound b a k m
    · rw [if_neg hm,abs_zero]
      exact mul_nonneg (bond_majorant_nonneg b a k) (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _)


theorem cutoff_rec_growth {ι : Type*} (K : ι → Kernel) (u : ι → ℕ → ℤ → ℝ) (j : ℤ) (A c B : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B)
    (hK : ∀ s i m, ‖K s i m‖ ≤ A*Real.exp (-c*d i m))
    (hBond : ∀ s q m, q ≤ N → |u s q m| ≤ B*W m^q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q ≤ N, ∀ s i,
      ‖cutoffRec (K s) (u s) q i j‖ ≤ D*W i^q := by
  induction N with
  | zero =>
    refine ⟨A,hA,?_⟩
    intro q hq s i
    have he : q=0 := by omega
    subst q
    rw [cutoffRec,pow_zero,mul_one]
    have hexp : Real.exp (-c*d i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i j)])
    exact (hK s i j).trans (by simpa using mul_le_mul_of_nonneg_left hexp hA)
  | succ N ih =>
    obtain ⟨D,hD,hprev⟩ := ih (fun s q m hq => hBond s q m (by omega))
    let Q : ℝ := rowFactor A c 0 (N+1)*B*D
    have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (rowFactor_nonneg hA hc _ _) hB) hD
    let D' : ℝ := D+((N+1:ℕ):ℝ)*Q
    have hD' : 0 ≤ D' := by dsimp [D']; positivity
    refine ⟨D',hD',?_⟩
    intro q hq s i
    by_cases hlow : q ≤ N
    · exact (hprev q hlow s i).trans (mul_le_mul_of_nonneg_right
        (by dsimp [D']; have h := mul_nonneg (show (0:ℝ) ≤ ((N+1:ℕ):ℝ) by positivity) hQ; linarith : D ≤ D') (pow_nonneg (by linarith [W_ge_one i]) _))
    · have he : q=N+1 := by omega
      subst q
      rw [cutoffRec]
      have hterm (k : Fin (N+1)) :
          ‖localAction (K s) (u s (k.val+1))
            (fun m => cutoffRec (K s) (u s) (N-k.val) m j) i‖ ≤ Q*W i^(N+1) := by
        have hk := k.isLt
        have h := weighted_action_bound
          (K s)
          (u s (k.val+1))
          (fun m => cutoffRec (K s) (u s) (N-k.val) m j)
          A c B D (N-k.val) (k.val+1) hA hc hB hD (hK s)
          (fun m => hBond s (k.val+1) m (by omega))
          (fun m => hprev (N-k.val) (by omega) s m) i
        have hadd : N-k.val+(k.val+1)=N+1 := by omega
        change ‖localAction (K s) (u s (k.val+1))
          (fun m => cutoffRec (K s) (u s) (N-k.val) m j) i‖ ≤ _ at h
        simpa only [rowFactor, Q, hadd, zero_add] using h
      calc
        _ ≤ ∑ k : Fin (N+1), ‖localAction (K s) (u s (k.val+1))
            (fun m => cutoffRec (K s) (u s) (N-k.val) m j) i‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (N+1), Q*W i^(N+1) :=
          Finset.sum_le_sum (fun k hk => hterm k)
        _ = ((N+1:ℕ):ℝ)*Q*W i^(N+1) := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D']; linarith)
          (pow_nonneg (by linarith [W_ge_one i]) _)

theorem cutoff_jet_growth (b : Profiles) (a : ℝ) (U : Set ℂ)
    (A c : ℝ) (Q : ℕ) (hA : 0≤A) (hc : 0<c)
    (hK : ∀ z∈U, ∀ i m, ‖frozenKernel (b 0 a) z i m‖≤A*Real.exp (-c*d i m))
    (j : ℤ) :
    ∃ D : ℝ, 0≤D ∧ ∀ q≤Q, ∀ R : ℕ, ∀ z∈U, ∀ i,
      ‖cutoffJet b a z Q R q i j‖≤D*W i^q := by
  let B : ℝ := ∑ k∈range (Q+1), bondMajorant b a k
  have hB : 0≤B := Finset.sum_nonneg (fun k _ => bond_majorant_nonneg b a k)
  have hbond (R k : ℕ) (m : ℤ) (hk : k≤Q) :
      |(cutBond b a Q R m).coeff k|≤B*W m^k := by
    have h := Finset.single_le_sum (f := fun k => bondMajorant b a k)
      (fun k _ => bond_majorant_nonneg b a k) (Finset.mem_range.mpr (show k<Q+1 by omega))
    exact (cutoff_coefficient_bound b a Q R k hk m).trans
      (mul_le_mul_of_nonneg_right h (pow_nonneg (le_trans zero_le_one (W_ge_one m)) _))
  obtain ⟨D,hD,h⟩ := cutoff_rec_growth
    (fun s : ℕ × U => frozenKernel (b 0 a) (s.2:ℂ))
    (fun s : ℕ × U => fun k m => (cutBond b a Q s.1 m).coeff k)
    j A c B Q hA hc hB (fun s i m => hK s.2 s.2.property i m)
    (fun s k m hk => hbond s.1 k m hk)
  exact ⟨D,hD,fun q hq R z hz i => h q hq (R,⟨z,hz⟩) i⟩

end UniformLanczos.M12CutoffRecursiveGrowth
#print axioms UniformLanczos.M12CutoffRecursiveGrowth.cutoff_rec_growth
#print axioms UniformLanczos.M12CutoffRecursiveGrowth.cutoff_coefficient_bound
#print axioms UniformLanczos.M12CutoffRecursiveGrowth.cutoff_jet_growth
