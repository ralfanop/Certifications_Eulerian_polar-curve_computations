import Manuscript15.ToroidalPhase
noncomputable section
open Finset
namespace Manuscript15.ToroidalFourPhase
open Manuscript15.ToroidalPhase
def original (t : ℝ) (i : Fin 4) := if i=0 then -t else t
def reflected (t : ℝ) (i : Fin 4) := if i=0 then -2*t else 0
theorem original_phase (t : ℝ) : fullPhase (univ : Finset (Fin 4)) (original t) 4=8*|t| := by
  simp [fullPhase,P,S,original,Fin.sum_univ_succ,abs_neg]
  rw [show -t+t+t+t=2*t by ring]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  ring
theorem reflected_phase (t : ℝ) : fullPhase (univ : Finset (Fin 4)) (reflected t) 4=6*|t| := by
  simp [fullPhase,P,S,reflected,Fin.sum_univ_succ,abs_mul]
  <;> ring
theorem distance_equal (D t : ℝ) :
    distSq (univ : Finset (Fin 4)) (original t) D =
    distSq (univ : Finset (Fin 4)) (reflected t) D := by
  simp [distSq,Q,S,original,reflected,Fin.sum_univ_succ]
  ring
theorem range_extension :
    (Real.pi/6)/(Real.pi/8)=4/3 := by
  field_simp [Real.pi_ne_zero]
  <;> ring
end Manuscript15.ToroidalFourPhase
#print axioms Manuscript15.ToroidalFourPhase.original_phase
#print axioms Manuscript15.ToroidalFourPhase.reflected_phase
#print axioms Manuscript15.ToroidalFourPhase.distance_equal
#print axioms Manuscript15.ToroidalFourPhase.range_extension
