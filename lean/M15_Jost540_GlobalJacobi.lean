import M15_Jost540_RankJacobi

/-! Jacobi variation of the concrete minor/Jost determinant on the whole
regular coupling set. In particular at zero coupling and at all real
centres, for every positive real wave number. -/
noncomputable section
set_option maxHeartbeats 2500000
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm

variable (P : Profile)
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H
local notation "V" => volterraOp P
local notation "D" => concreteMinorDet P
local notation "N" => fun σ z => 1-V σ z
local notation "Q" => fun σ z => Ring.inverse (1-V σ z)

theorem volterra_inverse_deriv (σ : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Ring.inverse (1-V σ w))
      ((Q σ z)*volterraSlope P σ*(Q σ z)) z := by
  have hu := volterra_inverse_unit P σ z
  let J := hu.unit
  have hJ : (↑J : Op) = 1-V σ z := hu.unit_spec
  have hd : HasDerivAt (fun w : ℂ => 1-V σ w) (-volterraSlope P σ) z :=
    (volterraOp_deriv P σ z).const_sub 1
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) J
  rw [hJ] at hi
  have he := hi.comp_hasDerivAt z hd
  have hinv : (↑J⁻¹ : Op) = Q σ z := by rw [← Ring.inverse_unit,hJ]
  convert he using 1
  simp only [hinv,neg_apply,mulLeftRight_apply,mul_neg,neg_mul,neg_neg]

theorem concrete_det_rank_formula (σ : ℝ) (z : ℂ) :
    D σ z = 1 + rankFunctional P σ z (Q σ z (rankVector P)) := by
  exact (global_rank_correction P σ z).symm

theorem concrete_det_deriv_rank (σ : ℝ) (z : ℂ) :
    HasDerivAt (D σ) (functionalSlope P σ (Q σ z (rankVector P)) +
      rankFunctional P σ z ((Q σ z * volterraSlope P σ * Q σ z) (rankVector P))) z := by
  have he : D σ = fun w : ℂ => 1+rankFunctional P σ w (Q σ w (rankVector P)) :=
    funext (concrete_det_rank_formula P σ)
  rw [he]
  have hq := (ContinuousLinearMap.apply ℂ H (rankVector P)).hasFDerivAt.comp_hasDerivAt z
    (volterra_inverse_deriv P σ z)
  exact ((rankFunctional_deriv P σ z).clm_apply hq).const_add 1

theorem rank_update_affine (σ : ℝ) (z : ℂ) :
    updateRank (rankVector P) (rankFunctional P σ z) =
      updateRank (rankVector P) (rankFunctional P σ 0) +
        z • updateRank (rankVector P) (functionalSlope P σ) := by
  rw [rankFunctional_affine]
  ext f
  simp [updateRank,functionalSlope,add_smul,smul_smul]

theorem rankOp_eq_update (σ : ℝ) (z : ℂ) :
    rankOp P σ z = updateRank (rankVector P) (rankFunctional P σ z) :=
  rankKernel_rank_one P σ z

theorem conjugated_pencil_rank (σ : ℝ) (z : ℂ) :
    phaseOp P false * outgoingPencil P σ z * phaseOp P true =
      1-V σ z + updateRank (rankVector P) (rankFunctional P σ z) := by
  rw [outgoingPencil_phase,rankOp_eq_update]

theorem phase_slope (σ : ℝ) :
    phaseOp P false * ((-(σ:ℂ)) • (P.G*P.Wop)) * phaseOp P true =
      -volterraSlope P σ + updateRank (rankVector P) (functionalSlope P σ) := by
  have hep : outgoingPencil P σ 1 - outgoingPencil P σ 0 =
      (-(σ:ℂ)) • (P.G*P.Wop) := by
    rw [outgoingPencil_zero,outgoingPencil,couplingOp_eq]
    simp only [one_mul,mul_sub,mul_smul_comm,neg_smul]
    abel
  have h := congrArg (fun z : Op => phaseOp P false * z * phaseOp P true) hep
  simp only [mul_sub,sub_mul,conjugated_pencil_rank] at h
  rw [volterraOp_affine P σ 1,rank_update_affine P σ 1,one_smul,one_smul] at h
  rw [← h]
  unfold volterraSlope
  abel

theorem concrete_det_trace_response {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (z : ℂ) (hd : D σ z ≠ 0) :
    tr e (Ring.inverse (outgoingPencil P σ z) * ((-(σ:ℂ)) • (P.G*P.Wop))) =
      (D σ z)⁻¹ * (functionalSlope P σ (Q σ z (rankVector P)) +
        rankFunctional P σ z ((Q σ z * volterraSlope P σ * Q σ z) (rankVector P))) := by
  let S := phaseOp P false
  let T := phaseOp P true
  let L := outgoingPencil P σ z
  let A := (-(σ:ℂ)) • (P.G*P.Wop)
  have hS : S*T=1 := phaseOp_inverse_left P
  have hT : T*S=1 := phaseOp_inverse_right P
  have hL : IsUnit L := outgoingPencil_unit P σ z hd
  have hA : Nuclear A := nuc_smul _ (P.G_astra_nuclear.right P.Wop) _
  have hn : Nuclear (Ring.inverse L*A) := hA.left _
  have hs : tr e (Ring.inverse (S*L*T)*(S*A*T)) = tr e (Ring.inverse L*A) := by
    rw [similarity_inverse _ _ _ hL hT hS]
    have he : (S*Ring.inverse L*T)*(S*A*T) = S*(Ring.inverse L*A)*T := by
      calc
        _ = S*Ring.inverse L*(T*S)*A*T := by noncomm_ring
        _ = _ := by rw [hT,mul_one]; noncomm_ring
    rw [he,trace_similarity e hn S T hT]
  change tr e (Ring.inverse L*A) = _
  rw [← hs]
  change tr e (Ring.inverse (phaseOp P false*outgoingPencil P σ z*phaseOp P true)*
    (phaseOp P false*((-(σ:ℂ)) • (P.G*P.Wop))*phaseOp P true)) = _
  rw [conjugated_pencil_rank,phase_slope]
  have hden : 1+rankFunctional P σ z (Q σ z (rankVector P)) ≠ 0 := by rwa [← concrete_det_rank_formula]
  rw [rank_pencil_trace_response e _ _ _ _ _ (volterra_inverse_unit P σ z) (volterraSlope_nuclear P σ)
    (volterra_inverse_slope_trace P e σ z) hden,← concrete_det_rank_formula]

theorem concrete_det_jacobi_at {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (z : ℂ) (hd : D σ z ≠ 0) :
    HasDerivAt (D σ)
      (-(σ:ℂ)*D σ z*tr e (Ring.inverse (outgoingPencil P σ z)*(P.G*P.Wop))) z := by
  have ht := concrete_det_trace_response P e σ z hd
  rw [mul_smul_comm,trace_smul] at ht
  convert concrete_det_deriv_rank P σ z using 1
  field_simp [hd] at ht
  simp only [mul_apply] at ht ⊢
  linear_combination ht

theorem concrete_det_zero_ne (σ : ℝ) : D σ 0 ≠ 0 := by
  rw [concrete_integral_minor_jost_pais P]
  exact_mod_cast real_incoming_nonzero P σ 0

theorem concrete_det_zero_common (σ τ : ℝ) : D σ 0 = D τ 0 := by
  unfold concreteMinorDet
  congr 1
  funext y
  simp [couplingWeight]

theorem concrete_det_jacobi {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    Jacobi e P.G P.V P.Wop σ (D σ) := by
  have ha : AnalyticAt ℂ (D σ) 0 := (concrete_minor_det_entire P σ).analyticAt 0
  refine ⟨ha,concrete_det_zero_ne P σ,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne (concrete_det_zero_ne P σ)] with z hz
  have h := concrete_det_jacobi_at P e σ z hz
  have he : outgoingPencil P σ z = line P.G P.V P.Wop σ z := by
    rw [outgoingPencil,couplingOp_eq,line]
  rwa [he] at h

theorem concrete_det_relative_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    (fun z => D σ z / D σ 0) =ᶠ[𝓝 0] det e (outgoingRadial P) σ :=
  eq2156 e P.G P.V P.Wop P.G_astra_nuclear (outgoingPencil_base_unit P) σ _ (concrete_det_jacobi P e σ)

theorem concrete_det_relative_entire (σ : ℝ) :
    Differentiable ℂ (fun z => D σ z / D σ 0) :=
  (concrete_minor_det_entire P σ).div_const _

theorem concrete_det_relative_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] det e (outgoingRadial P) σ) :
    F = fun z => D σ z / D σ 0 := by
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((concrete_det_relative_entire P σ).differentiableOn.analyticOnNhd isOpen_univ)
    (hg.trans (concrete_det_relative_germ P e σ).symm)

theorem concrete_det_apex {ι : Type*} (e : HilbertBasis ι ℂ H) :
    Statement e (outgoingRadial P) (D 1) (D (-1)) := by
  exact from_resolvents e (outgoingRadial_nuclear P)
    ((jacobi_iff e P.G P.V P.Wop (outgoingPencil_base_unit P) 1 _).mp (concrete_det_jacobi P e 1))
    ((jacobi_iff e P.G P.V P.Wop (outgoingPencil_base_unit P) (-1) _).mp (concrete_det_jacobi P e (-1)))
    (concrete_det_zero_common P (-1) 1)

end M15.Jost522.Fredholm.Parametric
