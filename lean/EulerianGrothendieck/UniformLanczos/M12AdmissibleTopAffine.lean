import UniformLanczos.M12FollowupR2
import UniformLanczos.M12FullContourIntegrability

set_option maxHeartbeats 6000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualAffineResponse20261205 UniformLanczos.ActualContourAffine20261205
open UniformLanczos.M12FollowupR2 UniformLanczos.M12FullContourIntegrability
namespace UniformLanczos.M12AdmissibleTopAffine


theorem admissible_top_term_summable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : ℤ) :
    Summable (topTerm b a (γ a t) q i j) := by
  have h := admissible_insertion_summable b f γ N a ha hb hγ t ht q q i j
  simpa only [Nat.sub_self,resolvent_zero,topTerm] using h

theorem actual_top_affine_admissible (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N n : ℕ) (hn : n+1<N) (a : ℝ) (ha : 0<a)
    (hb : b 0 a=leading a) (hγ : AdmissibleAt f γ b N a) :
    contourG f γ b a (n+1) - contourG f γ (withoutTop b (n+1)) a (n+1) =
      (b (n+1) a:ℂ)*responseContour f γ (b 0 a) a := by
  let c := withoutTop b (n+1)
  have hbase : c 0 a=b 0 a := by simp [c,withoutTop]
  have hc : AdmissibleAt f γ c N a := by
    unfold AdmissibleAt at hγ ⊢
    rw [hbase]
    exact hγ
  have hp : ∀ k<n+1,b k=c k := by
    intro k hk
    simp [c,withoutTop,ne_of_lt hk]
  have hsum (d : Profiles) (hd : d 0 a=leading a) (hg : AdmissibleAt f γ d N a) :
      ∀ t∈uIcc (0:ℝ) 1, Summable (topTerm d a (γ a t) (n+1) 0 (-1)) := by
    intro t ht
    exact admissible_top_term_summable d f γ N (n+1) a ha hd hg t
      (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht) 0 (-1)
  have h := contour_top_difference f γ b c a n hp
    (hsum b hb hγ) (hsum c (hbase.trans hb) hc)
    (actual_contour_integrable b f γ N (n+1) hn a ha hb hγ)
    (actual_contour_integrable c f γ N (n+1) hn a ha (hbase.trans hb) hc)
  simpa [c,withoutTop] using h


end UniformLanczos.M12AdmissibleTopAffine
#print axioms UniformLanczos.M12AdmissibleTopAffine.admissible_top_term_summable
#print axioms UniformLanczos.M12AdmissibleTopAffine.actual_top_affine_admissible
