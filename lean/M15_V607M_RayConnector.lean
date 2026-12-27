import M15_V607M_InteractionBounds

/-! A genuine all-order radial ray approximation transported over the
nonprincipal connector. The ray coefficients still depend on the moving
generator; no frequency-independent logarithmic expansion of those
coefficients is inferred from this radial estimate. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def interactionSeed (x : ℝ) (u : ℂ) : State :=
  (1-u/2,m.arcF x (turnShift k n j)*u)

theorem interactionSeed_exact (x : ℝ) (h : m.S x (turnShift k n j)≠0) :
    m.interactionState x (turnShift k n j)=
      m.interactionSeed x (m.U x (turnShift k n j)/m.S x (turnShift k n j)) := by
  apply Prod.ext <;> simp only [interactionState,interactionSeed]
  · rw [sub_div,div_self h]
    simp only [div_eq_mul_inv]
    ring
  · ring

theorem interactionSeed_error (x : ℝ) (u v : ℂ) {C : ℝ} (hC : 1≤C)
    (hF : ‖m.arcF x (turnShift k n j)‖≤C) :
    ‖m.interactionSeed x u-m.interactionSeed x v‖≤C*‖u-v‖ := by
  unfold interactionSeed
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖1-u/2-(1-v/2)‖≤_
    rw [show 1-u/2-(1-v/2)=-(u-v)/2 by ring,norm_div,norm_neg,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  · change ‖m.arcF x (turnShift k n j)*u-m.arcF x (turnShift k n j)*v‖≤_
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hF (norm_nonneg _)

theorem ray_projective_seed {x : ℝ} (hx : m.cutoff<x)
    (hS : m.S x (turnShift k n j)≠0) :
    m.U x (turnShift k n j)/m.S x (turnShift k n j)=
      -(m.ray hx).scaledRiccati (rayScale g.generator x) x/((g.generator.distance x:ℂ)^2) := by
  let d := (g.generator.distance x:ℂ)
  let y := turnShift k n j
  let ray := m.ray hx
  have hd : d≠0 := by dsimp only [d]; exact_mod_cast (g.movingD_pos (m.pos_of_cutoff hx)).ne'
  have hs := congrArg Prod.fst (m.ray_seed_exact hx)
  have hu := congrArg Prod.snd (m.ray_seed_exact hx)
  change m.S x y-1=modulation (g.movingR x) (ray.coordinate x) (ray.jost x)-1 at hs
  change m.U x y=modMomentum (g.movingR x) (ray.coordinate x) (ray.jost x) (ray.spatialMomentum x) at hu
  have hs' := sub_left_inj.mp hs
  have he : I*g.movingQ x= -g.movingR x := by rw [LogGeometry.movingQ,LogGeometry.movingR,← mul_div_assoc,Complex.I_mul_I]; ring
  have hr : g.movingR x=1/d := rfl
  have hs'' : m.S x y=ray.normalizedJost x := by
    rw [hs',modulation,jost]
    rw [he,← mul_assoc,← Complex.exp_add]
    simp
  have hu' : m.U x y= -ray.modTail x/g.movingR x := by
    rw [hu,modMomentum,spatialMomentum,jost]
    rw [he]
    have hE : Complex.exp (g.movingR x*ray.coordinate x)*Complex.exp (-g.movingR x*ray.coordinate x)=1 := by
      rw [← Complex.exp_add]
      simp
    rw [show Complex.exp (g.movingR x*ray.coordinate x)*
      (Complex.exp (-g.movingR x*ray.coordinate x)*(-g.movingR x*ray.normalizedJost x-ray.modTail x)+
      g.movingR x*(Complex.exp (-g.movingR x*ray.coordinate x)*ray.normalizedJost x))=
      (Complex.exp (g.movingR x*ray.coordinate x)*Complex.exp (-g.movingR x*ray.coordinate x))*
      (-ray.modTail x) by ring,hE,one_mul]
  have hfn : ray.normalizedJost x≠0 := hs''.symm.trans_ne hS
  rw [hu',hs'',hr,scaledRiccati,rayScale_eq _ (le_refl x),riccati]
  change (-ray.modTail x/(1/d))/ray.normalizedJost x= -(d^3*(ray.modTail x/ray.normalizedJost x))/d^2
  field_simp [hd,hfn] <;> ring

def radialInteractionSeed (x : ℝ) (N : ℕ) : State :=
  if h : m.cutoff<x then m.interactionSeed x
    (-(m.ray h).radialProfileTruncation x N x/((g.generator.distance x:ℂ)^2)) else 0

def radialConnectorState (x : ℝ) (N J : ℕ) (t : ℝ) : State :=
  connectorPicard (m.arcInteraction x) (turnShift k n j) (m.radialInteractionSeed x N) J t

theorem radial_connector_all_orders :
    ∃ K A : ℝ, 0≤K ∧ 0≤A ∧ ∃ E : ℕ→ℝ, (∀ N, 0≤E N) ∧
      ∀ᶠ x : ℝ in atTop, ∀ N J : ℕ, ∀ t∈uIcc (turnShift k n j) 0,
        ‖m.interactionState x t-m.radialConnectorState x N J t‖≤
          E N*(1/g.generator.distance x^2)^(N+2)+2*A*(K/g.generator.distance x^2)^J := by
  obtain ⟨K,A,hK,hA,h⟩ := m.interaction_picard_error
  obtain ⟨T,C,hT,hC,E,hE,hRay⟩ := fixed_ray_radial_coefficients g.hk g.hn c (turnShift k n j)
  obtain ⟨K',A',hK',hA',hb⟩ := m.interaction_uniform_bound
  let M := Real.exp 4
  have hM : 1≤M := by dsimp [M]; exact Real.one_le_exp (by norm_num)
  refine ⟨K,A,hK,hA,fun N => 2*M*E N,fun N => by have := hE N; positivity,?_⟩
  filter_upwards [h,hb,m.arc_phase_bound,eventually_ge_atTop T,eventually_gt_atTop m.cutoff] with x hx hb' hf hxT hcut
  intro N J t ht
  let y := turnShift k n j
  let d := g.generator.distance x
  have hd0 := g.movingD_pos (m.pos_of_cutoff hcut)
  have hSn : m.S x y≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hb' y left_mem_uIcc).2.2.1)
  let ray := m.ray hcut
  let a := ray.scaledRiccati (rayScale g.generator x) x
  let b := ray.radialProfileTruncation x N x
  have hRay' : ‖a-b‖≤E N*(1/d^2)^(N+1) := (hRay x hxT ray (m.ray_R_lt hcut) N x le_rfl).2
  have hSeed : ‖m.interactionState x y-m.radialInteractionSeed x N‖≤M*E N*(1/d^2)^(N+2) := by
    rw [m.interactionSeed_exact x hSn,m.ray_projective_seed hcut hSn,radialInteractionSeed,dif_pos hcut]
    change ‖m.interactionSeed x (-a/(d:ℂ)^2)-m.interactionSeed x (-b/(d:ℂ)^2)‖≤_
    refine (m.interactionSeed_error x _ _ hM (hf y left_mem_uIcc).2).trans ?_
    rw [show -a/(d:ℂ)^2- -b/(d:ℂ)^2=-(a-b)/(d:ℂ)^2 by ring,
      norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd0.le]
    calc
      _ ≤ M*(E N*(1/d^2)^(N+1)/d^2) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have he : 0≤M*E N*(1/d^2)^(N+2) := by have := hE N; positivity
  exact (hx _ _ he hSeed J t ht).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.MovingFamily
