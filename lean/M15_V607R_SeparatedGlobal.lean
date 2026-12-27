import M15_V607R_AbsoluteEndpointJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The separated outer arrays can replace the previous mixed profiles in
the exact moving connector, with independently prescribed radial and inverse
logarithmic accuracy. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.CentralODE RayData

theorem logRate_square_eventually :
    ∀ᶠ ell : ℝ in atTop, (logRate ell)^2≤1/ell := by
  have h := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).def (c:=1) zero_lt_one
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with ell h he
  have hp : 0<ell := zero_lt_one.trans_le he
  have hl : 0≤Real.log ell := Real.log_nonneg he
  have hs : Real.log ell≤Real.sqrt ell := by
    simpa [Real.sqrt_eq_rpow,Real.norm_of_nonneg hl,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] using h
  have hh := pow_le_pow_left₀ hl hs 2
  rw [Real.sq_sqrt hp.le] at hh
  unfold logRate
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0<ell^2)).mpr
  rw [show 1/ell*ell^2=ell by field_simp <;> ring]
  exact hh

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)
include m

def separatedArray : ℕ→ℕ→ℂ[X] := Classical.choose m.separated_endpoint_mixed_error

theorem separatedArray_spec :
    (∀ i, (∀ l,(m.separatedArray i l).natDegree≤l) ∧
        HasLogLayers (fun ell => m.actualSheetRadialEndpoint (logarithmicRayPoint g.hk n ell) i) (m.separatedArray i)) ∧
      ∀ N L : ℕ, ∃ E H : ℝ, 0≤E ∧ 0≤H ∧
        ∀ᶠ ell in atTop, ∀ hc : m.cutoff<logarithmicRayPoint g.hk n ell,
          let x := logarithmicRayPoint g.hk n ell
          ‖(m.ray hc).scaledRiccati (rayScale (scaledGenerator k g.hk.le n) x) x-
            separatedEndpoint m.separatedArray N L ell‖≤E*(1/(Real.exp ell)^2)^(N+1)+H*(logRate ell)^(L+1) :=
  Classical.choose_spec m.separated_endpoint_mixed_error

def separatedProfile (N L : ℕ) (x : ℝ) : ℂ :=
  separatedEndpoint m.separatedArray N (2*L+1) (Real.log (g.generator.distance x))

theorem separatedProfile_accuracy (N L : ℕ) :
    ∃ E F : ℝ, 0≤E ∧ 0≤F ∧ ∀ᶠ x in atTop, ∀ hx : m.cutoff<x,
      ‖(m.ray hx).scaledRiccati (rayScale g.generator x) x-m.separatedProfile N L x‖≤
        E*(1/g.generator.distance x^2)^(N+1)+F/(Real.log (g.generator.distance x))^(L+1) := by
  obtain ⟨E,F,hE,hF,h⟩ := m.separatedArray_spec.2 N (2*L+1)
  refine ⟨E,F,hE,hF,?_⟩
  have hl := log_distance_tendsto g.hk n
  filter_upwards [hl.eventually h,hl.eventually logRate_square_eventually,
    hl.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℝ)] with x h hsq hell hx0
  intro hx
  let ell := Real.log (g.generator.distance x)
  have hd : 0<g.generator.distance x := hx0.trans_le (g.generator.distance_ge hx0.le)
  have hx' : logarithmicRayPoint g.hk n ell=x := by
    unfold logarithmicRayPoint ell
    rw [Real.exp_log hd]
    exact g.generator.U_distance x
  have hx'' : logarithmicRayPoint g.hk n (Real.log ((scaledGenerator k g.hk.le n).distance x))=x := hx'
  rw [hx''] at h
  have h' := h hx
  have hd' : 0<(scaledGenerator k g.hk.le n).distance x := hd
  simp only [Real.exp_log hd'] at h'
  refine h'.trans ?_
  apply add_le_add_left
  rw [show 2*L+1+1=2*(L+1) by omega,pow_mul,div_eq_mul_one_div,← one_div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq _) hF

def separatedConnector (x : ℝ) (N L : ℕ) (t : ℝ) : State :=
  m.connectorStateOf (m.separatedProfile N L) x (N+2) t

theorem separatedConnector_accuracy (N L : ℕ) :
    ∃ H : ℝ, 0≤H ∧ ∀ᶠ x : ℝ in atTop, ∀ t∈uIcc (turnShift k n j) 0,
      ‖m.interactionState x t-m.separatedConnector x N L t‖≤
        H/g.generator.distance x^2*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  obtain ⟨E,F,hE,hF,hEnd⟩ := m.separatedProfile_accuracy N L
  let err := fun x => E*(1/g.generator.distance x^2)^(N+1)+F/(Real.log (g.generator.distance x))^(L+1)
  have hlog := log_distance_tendsto g.hk n
  have hd := real_distance_atTop g.hk n
  have hErr : ∀ᶠ x in atTop, 0≤err x := by
    filter_upwards [hd.eventually (eventually_ge_atTop (1:ℝ)),hlog.eventually (eventually_ge_atTop (1:ℝ))] with x hx he
    have hdx : 0<g.generator.distance x := zero_lt_one.trans_le hx
    have hex : 0<Real.log (g.generator.distance x) := zero_lt_one.trans_le he
    dsimp only [err]
    positivity
  obtain ⟨K,A,hK,hA,hPic⟩ := m.approximate_connector_transport (m.separatedProfile N L) err hErr hEnd
  let H := 2*Real.exp 4*(E+F)+2*A*K^(N+2)
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  filter_upwards [hPic,hd.eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with x hx hdx hex
  intro t ht
  exact (hx (N+2) t ht).trans
    (mixed_picard_bound (zero_lt_one.trans_le hdx) (zero_lt_one.trans_le hex) hE hF hK hA (Real.exp_pos 4).le N L)

def separatedMomentum (x : ℝ) (N L : ℕ) : ℂ :=
  m.connectorMomentum x (m.separatedConnector x N L 0)
theorem separatedMomentum_accuracy (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop,
      (m.interactionRecover x 0 (m.separatedConnector x N L 0)).1≠0 ∧
      ‖g.movingSheetMomentum c j x-m.separatedMomentum x N L‖≤
        C/g.generator.distance x^3*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  obtain ⟨H,hH,hConn⟩ := m.separatedConnector_accuracy N L
  obtain ⟨C,hC,hstab⟩ := m.connectorMomentum_stable
  let M := 8*(1+Real.exp 4)
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨C*H,by positivity,?_⟩
  have hD := real_distance_atTop g.hk n
  have he := log_distance_tendsto g.hk n
  filter_upwards [hConn,hstab,hD.eventually (eventually_ge_atTop (max 1 (2*M*H+1))),
    he.eventually (eventually_ge_atTop (1:ℝ))] with x hconn hs hd hell
  let d := g.generator.distance x
  let ell := Real.log d
  let z := m.separatedConnector x N L 0
  have hd1 : 1≤d := (le_max_left _ _).trans hd
  have hd0 : 0<d := zero_lt_one.trans_le hd1
  have hlarge : 2*M*H+1≤d := (le_max_right _ _).trans hd
  have hz : ‖m.interactionState x 0-z‖≤H/d^2*mixedFactor d ell N L :=
    hconn 0 right_mem_uIcc
  have hsmall := mixed_state_small hd1 hell hH hM hlarge N L
  obtain ⟨hnz,herr⟩ := hs z (hz.trans hsmall)
  refine ⟨hnz,herr.trans ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hC.le) hd0.le).trans_eq ?_
  change C*(H/d^2*mixedFactor d ell N L)/d=C*H/d^3*mixedFactor d ell N L
  rw [div_eq_mul_inv,div_eq_mul_inv,pow_succ']
  ring

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def separatedMovingMomentum (j : ℤ) (x : ℝ) (N L : ℕ) : ℂ :=
  (g.canonicalSheetFamily c j).separatedMomentum x N L
theorem finite_separated_momentum (S : Finset ℤ) (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      ‖g.movingSheetMomentum c j x-g.separatedMovingMomentum c j x N L‖≤
        C/g.generator.distance x^3*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  have H (j : ℤ) := (g.canonicalSheetFamily c j).separatedMomentum_accuracy N L
  choose C hC h using H
  let D := ∑ j∈S,C j
  have hD : 0≤D := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨D,hD,?_⟩
  have hu := finite_eventually_uniform S _ (fun j _ => h j)
  filter_upwards [hu,(real_distance_atTop g.hk n).eventually (eventually_ge_atTop (1:ℝ)),
    (log_distance_tendsto g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx hd hell
  intro j hj
  have hd0 : 0<g.generator.distance x := zero_lt_one.trans_le hd
  have he0 : 0<Real.log (g.generator.distance x) := zero_lt_one.trans_le hell
  have hCD : C j≤D := Finset.single_le_sum (fun i _ => hC i) hj
  exact (hx j hj).2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hCD (by positivity))
    (mixedFactor_nonneg hd0 he0 N L))

theorem separated_global_accuracy (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let e := energy ζ
      let b := g.separatedMovingMomentum c j x N L
      let err := C/d*mixedFactor d (Real.log d) N L
      δ/d≤‖g.transferA c e d b‖ ∧ δ/d≤‖g.transferB c e d b‖ ∧
      g.transferA c e d b≠0 ∧ g.transferB c e d b≠0 ∧
      ‖g.impedance c ζ-g.transferImpedance c e d b‖≤err ∧
      ‖g.admittance c ζ-g.transferAdmittance c e d b‖≤err ∧
      ‖g.projectiveOp c R ζ-g.transferOp c R e d b‖≤err := by
  obtain ⟨H,hH,hmom⟩ := g.finite_separated_momentum c S N L
  exact g.finite_mixed_center_transfer c S R hR N L
    (fun j x => g.separatedMovingMomentum c j x N L) H hH hmom

end LogGeometry
end M15.Normalized.ComplexGeometry
