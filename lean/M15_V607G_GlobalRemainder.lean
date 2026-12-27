import M15_V607G_TransferSeries
import M15_V607G_ExplicitGerm

/-! Quantitative transport of the frequency-independent mixed
approximation to both global scalar ratios and to the weighted
resolvent. The two moving parity denominators remain explicit. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)

def independentLogMomentum (_m : MovingFamily g c 0) (x : ℝ) (N : ℕ) : ℂ :=
  I*g.movingQ x-independentEndpoint (germCoefficient k n c) g.generator x N/(g.generator.distance x:ℂ)^3

theorem independentLogMomentum_bound :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ E H : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧ (∀ j, 0 ≤ H j) ∧
      ∀ x ≥ T, ∀ hx : m.cutoff < x, ∀ N : ℕ,
        ‖m.exactLogMomentum hx-m.independentLogMomentum x N‖ ≤
        (E N*(1/g.generator.distance x^2)^(N+1)+
          ∑ j ∈ Finset.range (N+1), (H j/x^2)*(1/g.generator.distance x^2)^j)/g.generator.distance x^3 := by
  obtain ⟨a,ha,T,hT,E,H,hE,hH,h⟩ := actual_independent_endpoint_mixed g.hk g.hn c
  have ha' := germCoefficient_unique g.hk g.hn c a ha
  subst a
  obtain ⟨S,hS,hr⟩ := m.realRay_eventual_regular
  refine ⟨max T S,hT.trans (le_max_left _ _),E,H,hE,hH,fun x hx hx' N => ?_⟩
  have hp := g.movingD_pos (m.pos_of_cutoff hx')
  have hf := (hr x ((le_max_right _ _).trans hx) hx').1
  have hd : (m.realRay hx').R < x := (m.realRay_R hx').trans_lt (m.ray_lt hx')
  have hb := h x ((le_max_left _ _).trans hx) (m.realRay hx') hd N
  have hm := (m.realRay hx').endpoint_logMomentum_error g.hk (m.pos_of_cutoff hx') hf
    (independentEndpoint (germCoefficient k n c) g.generator x N)
  unfold exactLogMomentum independentLogMomentum
  rw [← (m.realRay hx').logarithmicMomentum_eq hf]
  change _ ≤ _
  refine hm.le.trans ?_
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem realRay_transferOp_eq (R : ℝ) {x : ℝ} (hx : m.cutoff < x)
    (hf : (m.realRay hx).normalizedJost x ≠ 0) :
    g.projectiveOp c R (g.movingZ x)=g.transferOp c R (LogGeometry.energy (g.movingZ x))
      (g.generator.distance x) (m.exactLogMomentum hx) := by
  unfold LogGeometry.transferOp LogGeometry.projectiveOp exactLogMomentum
  rw [← m.realRay_impedance hx hf,← m.realRay_admittance hx hf]

/-- A single quantitative control for the two scalar quotients and
the operator, at arbitrary radial truncation order. The approximate
denominators must be nonzero, and the exact denominators are known
to be nonzero for all sufficiently large x. -/
theorem independentGlobal_bounds (R : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ E H : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧ (∀ j, 0 ≤ H j) ∧
      ∀ x ≥ T, ∀ hx : m.cutoff < x, ∀ N : ℕ,
        let e := LogGeometry.energy (g.movingZ x)
        let s := g.generator.distance x
        let ell := m.exactLogMomentum hx
        let mu := m.independentLogMomentum x N
        let δ := (E N*(1/s^2)^(N+1)+∑ j ∈ Finset.range (N+1), (H j/x^2)*(1/s^2)^j)/s^3
        let dA := ‖g.transferA c e s ell‖*‖g.transferA c e s mu‖
        let dB := ‖g.transferB c e s ell‖*‖g.transferB c e s mu‖
        g.transferA c e s mu ≠ 0 → g.transferB c e s mu ≠ 0 →
          0 < dA ∧ 0 < dB ∧
          ‖g.impedance c (g.movingZ x)-g.transferImpedance c e s mu‖ ≤ δ/dA ∧
          ‖g.admittance c (g.movingZ x)-g.transferAdmittance c e s mu‖ ≤ δ/dB ∧
          ‖g.projectiveOp c R (g.movingZ x)-g.transferOp c R e s mu‖ ≤
            δ/dB*‖g.evenOp c R e‖+δ/dA*‖g.oddOp c R e‖ := by
  obtain ⟨T,hT,E,H,hE,hH,h⟩ := m.independentLogMomentum_bound
  obtain ⟨S,hS,hr⟩ := m.realRay_eventual_regular
  refine ⟨max T S,hT.trans (le_max_left _ _),E,H,hE,hH,fun x hx hx' N => ?_⟩
  dsimp only
  intro hA' hB'
  obtain ⟨hf,hW⟩ := hr x ((le_max_right _ _).trans hx) hx'
  have hfg : g.rightProper c (g.movingZ x) (g.generator.distance x) ≠ 0 :=
    (congrArg Prod.fst (m.realRay_global hx')).trans_ne ((m.realRay hx').jost_ne_of_normalized hf)
  obtain ⟨hA,hB⟩ := g.transfer_denominators_nonzero c hfg hW
  rw [m.realRay_logMomentum_global hx' hf] at hA hB
  have ha := mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hA')
  have hb := mul_pos (norm_pos_iff.mpr hB) (norm_pos_iff.mpr hB')
  have hδ := h x ((le_max_left _ _).trans hx) hx' N
  let e := LogGeometry.energy (g.movingZ x)
  let s := g.generator.distance x
  let ell := m.exactLogMomentum hx'
  let mu := m.independentLogMomentum x N
  have hI := g.transferImpedance_norm c e s ell mu hA hA'
  have hD := g.transferAdmittance_norm c e s ell mu hB hB'
  have hO := g.transferOp_norm c R e s ell mu hA hA' hB hB'
  have hIA := m.realRay_impedance hx' hf
  have hDB := m.realRay_admittance hx' hf
  change g.impedance c (g.movingZ x)=g.transferImpedance c e s ell at hIA
  change g.admittance c (g.movingZ x)=g.transferAdmittance c e s ell at hDB
  rw [← hIA] at hI
  rw [← hDB] at hD
  rw [← m.realRay_transferOp_eq R hx' hf] at hO
  refine ⟨ha,hb,hI.trans_le (div_le_div_of_nonneg_right hδ ha.le),
    hD.trans_le (div_le_div_of_nonneg_right hδ hb.le),hO.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ hb.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ ha.le) (norm_nonneg _))

end MovingFamily
end M15.Normalized.ComplexGeometry
