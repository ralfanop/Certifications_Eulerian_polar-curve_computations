import M15_V574F_GaugeBlocks
import M15_Jost522_WeightedOperator

noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
local notation "H" => Ltwo ν
local notation "Op" => H →L[ℂ] H

theorem null_transfer (K L : BoundedKernel) (φ : ℝ → ℂ) (hφ : ∀ x, φ x ≠ 0)
    (h : ∀ x y, L.k x y = (φ x)⁻¹*K.k x y*φ y)
    (s : Set ℝ) (hs : MeasurableSet s)
    (hm : StronglyMeasurable φ) (hm' : StronglyMeasurable (fun x => (φ x)⁻¹))
    (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ x ∈ s, ‖φ x‖ ≤ B) (hc : ∀ x ∈ sᶜ, ‖(φ x)⁻¹‖ ≤ C)
    (hK : ‖K.op ν*cut ν s hs‖ < 1) (hL : ‖L.op ν*cut ν s hs‖ < 1)
    (f : H) (hf : f ≠ 0) (hker : (1+K.op ν : Op) f = 0) :
    ∃ g : H, g ≠ 0 ∧ (1+L.op ν : Op) g = 0 := by
  let P := cut ν s hs
  let Q := cut ν sᶜ hs.compl
  let A := (restrictedMult s hs φ hm B hB hb).op ν
  let D := (restrictedMult sᶜ hs.compl (fun x => (φ x)⁻¹) hm' C hC hc).op ν
  let T := K.op ν
  let S := L.op ν
  have hAP : A*S*P = P*T*A := gauge_block_AP ν K L φ hφ h s hs hm B hB hb
  have hAD : A*S*D = P*T*Q := gauge_block_AD ν K L φ hφ h s hs hm hm' B C hB hC hb hc
  have hDQ : D*T*Q = Q*S*D := gauge_block_DQ ν K L φ hφ h s hs hm' C hC hc
  have hDA : D*T*A = Q*S*P := gauge_block_DA ν K L φ h s hs hm hm' B C hB hC hb hc
  have hPQ : P+Q = (1:Op) := cut_add_compl ν s hs
  have hsplit (x : H) : P x+Q x = x := by
    change (P+Q) x = x
    rw [hPQ,one_apply]
  have hunit : IsUnit (1+S*P : Op) := by
    rw [show 1+S*P = 1-(-(S*P)) by abel]
    exact ⟨Units.oneSub _ (by simpa only [norm_neg] using hL),rfl⟩
  obtain ⟨J,hJ,hJ'⟩ := norm_small_jacobson P T hK
  let g := Ring.inverse (1+S*P) (-(S (D f)))
  have hg : (1+S*P : Op) g = -(S (D f)) := by
    change ((1+S*P)*Ring.inverse (1+S*P)) _ = _
    rw [Ring.mul_inverse_cancel _ hunit,one_apply]
  have hg' : g+S (P g) = -(S (D f)) := by exact hg
  have hf' : f+T f = 0 := hker
  have h1 := congrArg (fun x : H => A x) hg'
  simp only [map_add,map_neg] at h1
  have ha : A (S (P g)) = P (T (A g)) := congrArg (fun a : Op => a g) hAP
  have hd : A (S (D f)) = P (T (Q f)) := congrArg (fun a : Op => a f) hAD
  rw [ha,hd] at h1
  have h2 := congrArg (fun x : H => P x) hf'
  simp only [map_add,map_zero] at h2
  have h3 : P f+P (T (P f))+P (T (Q f)) = 0 := by
    rw [add_assoc,← map_add,← T.map_add,hsplit]
    exact h2
  have h4 : (1+P*T : Op) (A g) = (1+P*T : Op) (P f) := by
    change A g+P (T (A g)) = P f+P (T (P f))
    exact h1.trans (eq_neg_of_add_eq_zero_left h3).symm
  have hAg : A g = P f := by
    have hh := congrArg (fun x : H => J x) h4
    change (J*(1+P*T)) (A g) = (J*(1+P*T)) (P f) at hh
    rw [hJ',one_apply,one_apply] at hh
    exact hh
  have h5 := congrArg (fun x : H => D x) hf'
  simp only [map_add,map_zero] at h5
  have h6 : D f+Q (S (P g))+Q (S (D f)) = 0 := by
    calc
      _ = D f + (D*T*A) g + (D*T*Q) f := by rw [hDA,hDQ]; rfl
      _ = D f+D (T f) := by
        simp only [mul_apply,hAg,add_assoc,← map_add,hsplit]
      _ = 0 := h5
  have h7 := congrArg (fun x : H => Q x) hg'
  simp only [map_add,map_neg] at h7
  have hDf : D f = Q g := by
    have he : D f+Q (S (P g)) = Q g+Q (S (P g)) :=
      (eq_neg_of_add_eq_zero_left h6).trans h7.symm
    exact add_right_cancel he
  have hnull : (1+S : Op) g = 0 := by
    change g+S g = 0
    have he : g+S (P g)+S (D f) = 0 := by rw [hg',neg_add_cancel]
    rw [hDf,add_assoc,← map_add,hsplit] at he
    exact he
  refine ⟨g,?_,hnull⟩
  intro hgz
  have hp : P f = 0 := by rw [← hAg,hgz,map_zero]
  have hd : D f = 0 := by rw [hDf,hgz,map_zero]
  have hq : Q f = 0 := gauge_left_faithful ν φ hφ s hs hm' C hC hc f hd
  exact hf (by simpa only [hp,hq,zero_add] using (hsplit f).symm)

end M15.Jost522.Fredholm.ComplexWave
