import UniformLanczos.M12PolarExponentialBlock
import UniformLanczos.M12AngularGraphTransfer
import UniformLanczos.M12SuccessorAngular

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open UniformLanczos.M12PolarExponentialBlock UniformLanczos.M12AngularGraphTransfer
open UniformLanczos.M12FollowupA1 UniformLanczos.M12FollowupA2 UniformLanczos.M12SuccessorAngular
namespace UniformLanczos.M12AngularGraphActual

/-- The cosh factor commutes with the even projection. -/
theorem modulus_exp_commutes_even (u : Bonds) (t : ℝ) :
    Commute (exponential (polarModulus u) t) evenProjection := by
  have h : Commute (polarModulus u) evenProjection := by
    change polarModulus u*evenProjection = evenProjection*polarModulus u
    rw [(polar_modulus_support u).2.1,(polar_modulus_support u).2.2]
  exact (h.smul_left (t:ℂ)).exp_left ℂ

/-- The unique angular quotient has the required zero-extension support. -/
theorem angular_quotient_support (u : Bonds) (V P : Op)
    (hV : PolarBlock u (polarModulus u) V) (t : ℝ)
    (hP : P*(exponential (polarModulus u) t+exponential (polarModulus u) (-t)) =
      V*(exponential (polarModulus u) t-exponential (polarModulus u) (-t))) :
    P=oddProjection*P*evenProjection := by
  let D := polarModulus u
  let S := exponential D t+exponential D (-t)
  let W := exponential D t-exponential D (-t)
  have hc : Commute evenProjection S :=
    ((modulus_exp_commutes_even u t).add_left (modulus_exp_commutes_even u (-t))).symm
  have hd : Commute evenProjection W :=
    ((modulus_exp_commutes_even u t).sub_left (modulus_exp_commutes_even u (-t))).symm
  obtain ⟨Q,hQ,hu⟩ := angular_quotient_unique u V t
  have hnew : (oddProjection*P*evenProjection)*S = V*W := by
    calc
      _ = oddProjection*P*(S*evenProjection) := by rw [mul_assoc,hc.eq]
      _ = oddProjection*(P*S)*evenProjection := by simp only [mul_assoc]
      _ = oddProjection*(V*W)*evenProjection := by rw [hP]
      _ = (oddProjection*V*evenProjection)*W := by
        simp only [mul_assoc]
        rw [← hd.eq]
      _ = _ := by rw [← hV.2.2.2.2.2.2]
  exact (hu P hP).trans (hu _ hnew).symm

/-- The actual graph equation, with no assumed even-block identity.
The remaining angular norm and spectral radius are separate clauses. -/
theorem actual_angular_graph (u : Bonds) (V P : Op)
    (hV : PolarBlock u (polarModulus u) V) (t : ℝ)
    (hP : P*(exponential (polarModulus u) t+exponential (polarModulus u) (-t)) =
      V*(exponential (polarModulus u) t-exponential (polarModulus u) (-t))) (x : H) :
    symmetry u t x=x ↔ ∃ y : H, S0 y=y ∧ x=y+P y := by
  let D := polarModulus u
  let S := exponential D t+exponential D (-t)
  let C : Op := (1/2:ℂ) • S
  have hS : IsUnit S := modulus_cosh_unit u t
  have hc : Commute S evenProjection :=
    (modulus_exp_commutes_even u t).add_left (modulus_exp_commutes_even u (-t))
  have hC : IsUnit C := by
    have hs : IsUnit (algebraMap ℂ Op (1/2:ℂ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (1/2:ℂ)≠0)).map (algebraMap ℂ Op)
    change IsUnit ((1/2:ℂ) • S)
    rw [Algebra.smul_def]
    exact hs.mul hS
  have hblock : exponential (J u) t*evenProjection = (1+P)*C*evenProjection := by
    have h := polar_exponential_even u V hV t
    change (2:ℂ) • (exponential (J u) t*evenProjection) =
      S*evenProjection+V*((exponential D t-exponential D (-t))*evenProjection) at h
    have hp' : P*S = V*(exponential D t-exponential D (-t)) := hP
    have hb : (2:ℂ) • (exponential (J u) t*evenProjection) = (1+P)*S*evenProjection := by
      calc
        _ = S*evenProjection+V*((exponential D t-exponential D (-t))*evenProjection) := h
        _ = S*evenProjection+(P*S)*evenProjection := by rw [← mul_assoc,← hp']
        _ = _ := by
          rw [show (1+P)*S=S+P*S by rw [add_mul,one_mul]]
          exact (add_mul S (P*S) evenProjection).symm
    have hh := congrArg (fun A : Op => (1/2:ℂ) • A) hb
    change exponential (J u) t*evenProjection = (1+P)*((1/2:ℂ) • S)*evenProjection
    simpa only [smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul,
      mul_smul_comm,smul_mul_assoc] using hh
  exact fixed_graph_from_even_block u t P C hC (hc.smul_left (1/2:ℂ)) hblock x

end UniformLanczos.M12AngularGraphActual
#print axioms UniformLanczos.M12AngularGraphActual.modulus_exp_commutes_even
#print axioms UniformLanczos.M12AngularGraphActual.angular_quotient_support
#print axioms UniformLanczos.M12AngularGraphActual.actual_angular_graph
