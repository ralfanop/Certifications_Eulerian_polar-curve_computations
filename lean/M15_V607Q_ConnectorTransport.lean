import M15_V607P_AbsoluteSheetLogAudit

/-! Transport an arbitrary certified endpoint approximation through the
actual moving Jost connector. The endpoint input is deliberately abstract:
the Picard solver never needs to expand the endpoint coefficient arrays. -/
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def connectorStateOf (f : ℝ → ℂ) (x : ℝ) (J : ℕ) (t : ℝ) : State :=
  connectorPicard (m.arcInteraction x) (turnShift k n j)
    (m.interactionSeed x (-(f x)/((g.generator.distance x:ℂ)^2))) J t

theorem endpoint_seed_transport (x : ℝ) (hx : m.cutoff<x)
    (hS : m.S x (turnShift k n j)≠0) (b : ℂ) (D M : ℝ)
    (hM : 1≤M) (hF : ‖m.arcF x (turnShift k n j)‖≤M)
    (he : ‖(m.ray hx).scaledRiccati (rayScale g.generator x) x-b‖≤D) :
    ‖m.interactionState x (turnShift k n j)-
      m.interactionSeed x (-b/((g.generator.distance x:ℂ)^2))‖≤
        M*D/g.generator.distance x^2 := by
  let d := g.generator.distance x
  let a := (m.ray hx).scaledRiccati (rayScale g.generator x) x
  have hd := g.movingD_pos (m.pos_of_cutoff hx)
  rw [m.interactionSeed_exact x hS,m.ray_projective_seed hx hS]
  change ‖m.interactionSeed x (-a/(d:ℂ)^2)-
    m.interactionSeed x (-b/(d:ℂ)^2)‖≤_
  refine (m.interactionSeed_error x _ _ hM hF).trans ?_
  rw [show -a/(d:ℂ)^2- -b/(d:ℂ)^2=-(a-b)/(d:ℂ)^2 by ring,
    norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd.le]
  calc
    M*(‖a-b‖/d^2) ≤ M*(D/d^2) := by gcongr
    _ = M*D/d^2 := by ring

theorem approximate_connector_transport (f : ℝ → ℂ) (err : ℝ → ℝ)
    (he : ∀ᶠ x in atTop, 0≤err x)
    (hf : ∀ᶠ x in atTop, ∀ hx : m.cutoff<x,
      ‖(m.ray hx).scaledRiccati (rayScale g.generator x) x-f x‖≤err x) :
    ∃ K A : ℝ, 0≤K ∧ 0≤A ∧ ∀ᶠ x : ℝ in atTop,
      ∀ J : ℕ, ∀ t∈uIcc (turnShift k n j) 0,
        ‖m.interactionState x t-m.connectorStateOf f x J t‖≤
          2*(Real.exp 4*err x/g.generator.distance x^2)+
            2*A*(K/g.generator.distance x^2)^J := by
  obtain ⟨K,A,hK,hA,hPic⟩ := m.interaction_picard_error
  obtain ⟨K',A',hK',hA',hb⟩ := m.interaction_uniform_bound
  refine ⟨K,A,hK,hA,?_⟩
  have hM : 1≤Real.exp 4 := Real.one_le_exp (by norm_num)
  filter_upwards [hPic,hb,m.arc_phase_bound,eventually_gt_atTop m.cutoff,he,hf] with x hp hb' hF hx he' hf'
  intro J t ht
  have hS : m.S x (turnShift k n j)≠0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hb' _ left_mem_uIcc).2.2.1)
  have hseed := m.endpoint_seed_transport x hx hS (f x) (err x) (Real.exp 4) hM
    (hF _ left_mem_uIcc).2 (hf' hx)
  have hen : 0≤Real.exp 4*err x/g.generator.distance x^2 := by positivity
  exact hp _ _ hen hseed J t ht

end M15.Normalized.ComplexGeometry.MovingFamily
