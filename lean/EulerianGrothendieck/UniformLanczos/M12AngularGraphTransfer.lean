import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.M12AngularGraphTransfer

/-- Once the even exponential block is computed, invertibility and its
commutation with the even projection prove both directions of the actual
fixed-space graph equivalence, including the kernel and zero parameter. -/
theorem fixed_graph_from_even_block (u : Bonds) (t : ℝ) (P C : Op)
    (hC : IsUnit C) (hc : Commute C evenProjection)
    (hblock : exponential (J u) t*evenProjection =
      (1+P)*C*evenProjection) (x : H) :
    symmetry u t x=x ↔ ∃ y : H, S0 y=y ∧ x=y+P y := by
  obtain ⟨U,hU⟩ := hC
  have hi (y : H) : (↑(U⁻¹):Op) (C y)=y := by
    have hh : (↑(U⁻¹):Op)*C=1 := by rw [← hU]; exact U.inv_val
    exact congrArg (fun A : Op => A y) hh
  have hj (y : H) : C ((↑(U⁻¹):Op) y)=y := by
    have hh : C*(↑(U⁻¹):Op)=1 := by rw [← hU]; exact U.val_inv
    exact congrArg (fun A : Op => A y) hh
  have hinj : Function.Injective C := by
    intro a b hab
    rw [← hi a,← hi b,hab]
  have hcomm (y : H) : C (evenProjection y)=evenProjection (C y) :=
    congrArg (fun A : Op => A y) hc.eq
  have hformula (w : H) (hw : evenProjection w=w) :
      exponential (J u) t w=C w+P (C w) := by
    have h := congrArg (fun A : Op => A w) hblock
    change exponential (J u) t (evenProjection w)=
      C (evenProjection w)+P (C (evenProjection w)) at h
    rwa [hw] at h
  rw [contract_fixed_transport]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hwe := (contract_even_fixed w).1 hw
    refine ⟨C w,(contract_even_fixed (C w)).2 ?_,hformula w hwe⟩
    exact (hcomm w).symm.trans (congrArg C hwe)
  · rintro ⟨y,hy,rfl⟩
    let w : H := (↑(U⁻¹):Op) y
    have hwC : C w=y := hj y
    have hye := (contract_even_fixed y).1 hy
    have hwe : evenProjection w=w := by
      apply hinj
      rw [hcomm,hwC,hye]
    refine ⟨w,(contract_even_fixed w).2 hwe,?_⟩
    rw [hformula w hwe,hwC]

end UniformLanczos.M12AngularGraphTransfer
#print axioms UniformLanczos.M12AngularGraphTransfer.fixed_graph_from_even_block
