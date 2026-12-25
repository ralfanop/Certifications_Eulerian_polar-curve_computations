import M15_Jost540_GlobalJacobi

/-! Manuscript's relative determinant, shifted outgoing resolvent,
and reflected power-trace expansions at every real regular centre. -/
noncomputable section
set_option maxHeartbeats 1800000
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm
variable (P : Profile)
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H
local notation "D" => concreteMinorDet P

def shiftedRadial (σ d : ℝ) : Op :=
  radial P.G (couplingOp P σ (d:ℂ)) P.Wop

def regularCentre (σ d : ℝ) : Op := (σ:ℂ) • shiftedRadial P σ d

theorem shifted_base_unit (σ d : ℝ) :
    IsUnit (1+P.G*couplingOp P σ (d:ℂ)) := outgoingPencil_real_unit P σ d

theorem shiftedRadial_nuclear (σ d : ℝ) : Nuclear (shiftedRadial P σ d) :=
  radial_nuclear _ _ _ P.G_astra_nuclear

theorem regularCentre_nuclear (σ d : ℝ) : Nuclear (regularCentre P σ d) :=
  nuc_smul _ (shiftedRadial_nuclear P σ d) _

theorem shiftedRadial_equation (σ d : ℝ) :
    (1+P.G*couplingOp P σ (d:ℂ))*shiftedRadial P σ d = P.G*P.Wop :=
  radial_equation _ _ _ (shifted_base_unit P σ d)

theorem regularCentre_relative_equation (σ d : ℝ) :
    (1-((σ:ℂ)*(d:ℂ)) • outgoingRadial P)*regularCentre P σ d =
      (σ:ℂ) • outgoingRadial P := by
  let L := 1+P.G*P.V
  have hbase := outgoingPencil_base_unit P
  have he : L*((1-((σ:ℂ)*(d:ℂ)) • outgoingRadial P)*regularCentre P σ d) =
      L*((σ:ℂ) • outgoingRadial P) := by
    rw [← mul_assoc,← outgoingPencil_relative P σ (d:ℂ)]
    unfold outgoingPencil regularCentre
    rw [mul_smul_comm,shiftedRadial_equation,mul_smul_comm]
    change (σ:ℂ) • (P.G*P.Wop) = (σ:ℂ) • ((1+P.G*P.V)*outgoingRadial P)
    rw [outgoingRadial_eq]
  have hh := congrArg (fun X : Op => Ring.inverse L*X) he
  simp only [← mul_assoc,Ring.inverse_mul_cancel L hbase,one_mul] at hh
  exact hh

theorem shifted_line (σ d : ℝ) (w : ℂ) :
    outgoingPencil P σ ((d:ℂ)+w) = line P.G (couplingOp P σ (d:ℂ)) P.Wop σ w := by
  rw [outgoingPencil,line,couplingOp_eq,couplingOp_eq,add_mul,add_smul,sub_sub]

theorem shifted_det_analytic (σ d : ℝ) :
    AnalyticAt ℂ (fun w : ℂ => D σ ((d:ℂ)+w)) 0 := by
  exact ((concrete_minor_det_entire P σ).comp ((differentiable_const (d:ℂ)).add differentiable_id)).analyticAt 0

theorem shifted_det_nonzero (σ d : ℝ) : D σ (d:ℂ) ≠ 0 := by
  rw [concrete_integral_minor_jost_pais P]
  exact real_incoming_nonzero P σ d

theorem shifted_det_jacobi {ι : Type*} (e : HilbertBasis ι ℂ H) (σ d : ℝ) :
    Jacobi e P.G (couplingOp P σ (d:ℂ)) P.Wop σ (fun w : ℂ => D σ ((d:ℂ)+w)) := by
  have ha := shifted_det_analytic P σ d
  have h0 : (fun w : ℂ => D σ ((d:ℂ)+w)) 0 ≠ 0 := by
    simpa only [add_zero] using shifted_det_nonzero P σ d
  refine ⟨ha,h0,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne h0] with w hw
  have hd := concrete_det_jacobi_at P e σ ((d:ℂ)+w) hw
  have h := hd.comp w ((hasDerivAt_id w).const_add (d:ℂ))
  simpa only [Function.comp_def,_root_.id,mul_one,shifted_line P σ d w] using h

theorem shifted_det_relative {ι : Type*} (e : HilbertBasis ι ℂ H) (σ d : ℝ) :
    (fun w : ℂ => D σ ((d:ℂ)+w)/D σ (d:ℂ)) =ᶠ[𝓝 0] det e (shiftedRadial P σ d) σ := by
  simpa only [add_zero] using eq2156 e P.G (couplingOp P σ (d:ℂ)) P.Wop
    P.G_astra_nuclear (shifted_base_unit P σ d) σ _ (shifted_det_jacobi P e σ d)

theorem shifted_det_scaled_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ d : ℝ) :
    (fun w : ℂ => D σ ((d:ℂ)+w)/D σ (d:ℂ)) =ᶠ[𝓝 0] det e (regularCentre P σ d) 1 := by
  apply (shifted_det_relative P e σ d).trans
  filter_upwards with w
  unfold M15.Fredholm.det logDet regularCentre
  congr 1
  apply tsum_congr
  intro n
  unfold ell
  split_ifs with h
  · rfl
  · rw [smul_pow,trace_smul]
    simp only [Complex.ofReal_one,one_pow,one_mul]

def reflectedDet (σ : ℝ) : ℂ → ℂ := reflected (D σ)

theorem reflectedDet_real (σ d : ℝ) :
    reflectedDet P σ (d:ℂ) = (Complex.normSq (D σ (d:ℂ)):ℂ) := by
  simp only [reflectedDet,reflected,Pi.mul_apply,sharp,Complex.conj_ofReal]
  rw [Complex.mul_conj]

theorem reflectedDet_real_ne (σ d : ℝ) : reflectedDet P σ (d:ℂ) ≠ 0 := by
  rw [reflectedDet_real]
  have hn : 0 < Complex.normSq (D σ (d:ℂ)) := Complex.normSq_pos.mpr (shifted_det_nonzero P σ d)
  exact_mod_cast hn.ne'

theorem shifted_reflected_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ d : ℝ) :
    (fun w : ℂ => reflectedDet P σ ((d:ℂ)+w)) =ᶠ[𝓝 0]
      fun w => reflectedDet P σ (d:ℂ) * M15.Fredholm.H e (shiftedRadial P σ d) σ w := by
  have h := shifted_det_relative P e σ d
  have hg : (fun w : ℂ => D σ ((d:ℂ)+w)) =ᶠ[𝓝 0]
      fun w => D σ (d:ℂ)*det e (shiftedRadial P σ d) σ w := by
    filter_upwards [h] with w hw
    rw [mul_comm]
    exact (div_eq_iff (shifted_det_nonzero P σ d)).mp hw
  have he := reflected_eq e hg
  have hb : reflected (fun w : ℂ => D σ ((d:ℂ)+w)) =
      fun w => reflectedDet P σ ((d:ℂ)+w) := by
    funext w
    simp [reflectedDet,reflected,sharp,map_add,Complex.conj_ofReal]
  rw [hb] at he
  have hd : D σ (d:ℂ)*conj (D σ (d:ℂ)) = reflectedDet P σ (d:ℂ) := by
    simp [reflectedDet,reflected,sharp,Complex.conj_ofReal]
  simpa only [hd] using he

theorem shifted_reflected_log_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (σ d : ℝ) :
    Expands (negLog (fun w : ℂ => reflectedDet P σ ((d:ℂ)+w)))
      (fun n => (t e (regularCentre P σ d) (n+1) : ℂ)) := by
  have hj := shifted_reflected_germ P e σ d
  have hn := (congr_negLog hj).trans
    (negLog_scale (H_analytic e (shiftedRadial_nuclear P σ d) σ) (reflectedDet_real_ne P σ d))
  have he := eq2158 e (shiftedRadial_nuclear P σ d) σ
  have ht (n : ℕ) : ((σ:ℂ)^(n+1)) * (t e (shiftedRadial P σ d) (n+1):ℂ) =
      (t e (regularCentre P σ d) (n+1):ℂ) := by
    unfold t regularCentre
    rw [smul_pow,trace_smul,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    push_cast
    ring
  simp_rw [ht] at he
  filter_upwards [hn,he] with w hw hh
  rw [hw]
  exact hh

end M15.Jost522.Fredholm.Parametric
