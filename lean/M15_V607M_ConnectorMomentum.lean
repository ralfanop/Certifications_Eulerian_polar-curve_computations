import M15_V607M_RayConnector
import M15_V607H_FiniteSheetDenominators

/-! Projectively recover the momentum at the real matching point
from the transported outgoing state, with denominator protection. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

theorem interactionRecover_error (x v : ℝ) (a b : State) {C : ℝ} (hC : 1≤C)
    (hE : ‖m.arcE x v‖≤C) :
    ‖m.interactionRecover x v a-m.interactionRecover x v b‖≤(1+C)*‖a-b‖ := by
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖a.1+m.arcE x v*a.2/2-(b.1+m.arcE x v*b.2/2)‖≤_
    rw [show a.1+m.arcE x v*a.2/2-(b.1+m.arcE x v*b.2/2)=
      (a.1-b.1)+m.arcE x v*(a.2-b.2)/2 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    have h1 := norm_fst_le (a-b)
    have h2 := mul_le_mul hE (norm_snd_le (a-b)) (norm_nonneg _) (by positivity : 0≤C)
    change ‖a.1-b.1‖≤_ at h1
    change ‖m.arcE x v‖*‖a.2-b.2‖≤_ at h2
    nlinarith [mul_nonneg (show 0≤C by linarith) (norm_nonneg (a-b))]
  · change ‖m.arcE x v*a.2-m.arcE x v*b.2‖≤_
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul hE (norm_snd_le (a-b)) (norm_nonneg _) (by positivity : 0≤C)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

def connectorMomentum (x : ℝ) (z : State) : ℂ :=
  let w := m.interactionRecover x 0 z
  g.movingR x*(w.2/w.1-1)

theorem connectorMomentum_exact {x : ℝ} (hx : m.cutoff<x)
    (hs : m.S x (turnShift k n j)≠0) (h0 : m.S x 0≠0) :
    m.connectorMomentum x (m.interactionState x 0)=g.movingSheetMomentum c j x := by
  rw [connectorMomentum,m.interactionRecover_exact]
  dsimp only
  have h := m.matching_modulations hx
  rw [show (m.U x 0/m.S x (turnShift k n j))/(m.S x 0/m.S x (turnShift k n j))=
    m.U x 0/m.S x 0 by field_simp [hs,h0],h.1,h.2]
  let f := g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)
  let p := g.rightMom c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)
  let r := g.movingR x
  have hf : f≠0 := by
    intro hz
    apply h0
    rw [h.1]
    change Complex.exp 1*f=0
    rw [hz,mul_zero]
  have hr : r≠0 := g.movingR_ne (m.pos_of_cutoff hx)
  change r*(Complex.exp 1*(p+r*f)/r/(Complex.exp 1*f)-1)=p/f
  field_simp [hf,hr,Complex.exp_ne_zero]
  <;> ring

theorem connectorMomentum_stable :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ in atTop, ∀ z : State,
      let e := ‖m.interactionState x 0-z‖
      e≤1/(8*(1+Real.exp 4)) →
        (m.interactionRecover x 0 z).1≠0 ∧
        ‖g.movingSheetMomentum c j x-m.connectorMomentum x z‖≤C*e/g.generator.distance x := by
  let M := Real.exp 4
  have hM : 1≤M := by dsimp [M]; exact Real.one_le_exp (by norm_num)
  obtain ⟨K,A,hK,hA,hb⟩ := m.interaction_uniform_bound
  refine ⟨72*(1+M),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop m.cutoff,hb,m.arc_phase_bound] with x hx h hF
  intro z
  dsimp only
  intro he
  let y := turnShift k n j
  let w := m.interactionRecover x 0 z
  let u := m.interactionRecover x 0 (m.interactionState x 0)
  let E := (1+M)*‖m.interactionState x 0-z‖
  have hd := g.movingD_pos (m.pos_of_cutoff hx)
  have hy := h y left_mem_uIcc
  have hzero := h 0 right_mem_uIcc
  have hs : m.S x y≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy.2.2.1)
  have h0 : m.S x 0≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hzero.2.2.1)
  have heq := m.interactionRecover_exact x 0
  have hu : (1/4:ℝ)≤‖u.1‖ := by
    change (1/4:ℝ)≤‖(m.interactionRecover x 0 (m.interactionState x 0)).1‖
    rw [heq,norm_div]
    exact (le_div_iff₀ (norm_pos_iff.mpr hs)).mpr (by linarith [hy.2.2.2.1,hzero.2.2.1])
  have hu' : ‖u.2‖≤2 := by
    change ‖(m.interactionRecover x 0 (m.interactionState x 0)).2‖≤2
    rw [heq,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hs)).mpr (by linarith [hy.2.2.1,hzero.2.2.2.2])
  have hdiff : ‖w-u‖≤E := by
    rw [norm_sub_rev]
    exact m.interactionRecover_error x 0 _ _ hM (hF 0 right_mem_uIcc).1
  have ha : ‖w.1-u.1‖≤E := (norm_fst_le (w-u)).trans hdiff
  have hb : ‖w.2-u.2‖≤E := (norm_snd_le (w-u)).trans hdiff
  have hE : E≤1/8 := by
    dsimp [E,M] at *
    have H := mul_le_mul_of_nonneg_left he (by positivity : 0≤1+Real.exp 4)
    refine H.trans_eq ?_
    field_simp <;> ring
  obtain ⟨hn,hquot⟩ := quotient_perturbation_bound (a:=w.1) (b:=w.2) (A:=u.1) (B:=u.2)
    (d:=1/4) (by norm_num) hu (ha.trans (hE.trans_eq (by norm_num))) ha hb hu'
  refine ⟨hn,?_⟩
  rw [← m.connectorMomentum_exact hx hs h0]
  change ‖g.movingR x*(u.2/u.1-1)-g.movingR x*(w.2/w.1-1)‖≤_
  rw [← mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_sub_rev]
  have hr : ‖g.movingR x‖=1/g.generator.distance x := by
    rw [LogGeometry.movingR,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd.le]
  rw [hr]
  exact (mul_le_mul_of_nonneg_left hquot (by positivity)).trans_eq (by dsimp [E]; ring)

def radialSheetMomentum (x : ℝ) (N J : ℕ) : ℂ :=
  m.connectorMomentum x (m.radialConnectorState x N J 0)

/-- Every prescribed radial order is attained for the actual momentum
on the given sheet; the two independent iteration depths are explicit. -/
theorem radialSheetMomentum_accuracy (s : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop,
      ‖g.movingSheetMomentum c j x-m.radialSheetMomentum x s (s+1)‖≤
        C/g.generator.distance x^(2*s+3) := by
  obtain ⟨K,A,hK,hA,E,hE,h⟩ := m.radial_connector_all_orders
  obtain ⟨C,hC,hstab⟩ := m.connectorMomentum_stable
  let H := E s+2*A*K^(s+1)
  have hH : 0≤H := by have := hE s; dsimp [H]; positivity
  refine ⟨C*H,by positivity,?_⟩
  have hD := real_distance_atTop g.hk n
  filter_upwards [h,hstab,eventually_gt_atTop m.cutoff,
    hD.eventually (eventually_ge_atTop (max 1 (8*(1+Real.exp 4)*H+1)))] with x hx hs hc hd
  let d := g.generator.distance x
  change max 1 (8*(1+Real.exp 4)*H+1)≤d at hd
  have hd1 := (le_max_left _ _).trans hd
  have hd0 : 0<d := zero_lt_one.trans_le hd1
  let z := m.radialConnectorState x s (s+1) 0
  have he := hx s (s+1) 0 right_mem_uIcc
  have he' : ‖m.interactionState x 0-z‖≤H/d^(2*s+2) := by
    refine he.trans ?_
    change E s*(1/d^2)^(s+2)+2*A*(K/d^2)^(s+1)≤_
    rw [div_pow,div_pow,one_pow,← pow_mul,← pow_mul,mul_one_div]
    have hpow : d^(2*(s+1))≤d^(2*(s+2)) := pow_le_pow_right₀ hd1 (by omega)
    refine (add_le_add_right (div_le_div_of_nonneg_left (hE s) (by positivity) hpow) _).trans_eq ?_
    rw [show 2*(s+1)=2*s+2 by omega]
    dsimp [H]
    ring
  have hsmall : H/d^(2*s+2)≤1/(8*(1+Real.exp 4)) := by
    have hpow : d≤d^(2*s+2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1≤2*s+2 by omega)
    refine (div_le_div_of_nonneg_left hH hd0 hpow).trans ?_
    apply (div_le_div_iff₀ hd0 (by positivity)).mpr
    linarith [(le_max_right 1 (8*(1+Real.exp 4)*H+1)).trans hd]
  change ‖g.movingSheetMomentum c j x-m.connectorMomentum x z‖≤_
  refine ((hs z (he'.trans hsmall)).2.trans ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' hC.le) hd0.le).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,pow_succ']
  ring

end M15.Normalized.ComplexGeometry.MovingFamily
