import M15_V590O_LogConclusion

/-! Entire energy-dependent fundamental solutions with fixed Cauchy data.
All nonanalytic threshold and monodromy information is consequently
confined to the projective outgoing Cauchy data. -/
noncomputable section
set_option maxHeartbeats 1100000
open Set Complex Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.CentralODE M15.SpatialContinuation M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def energyA (_g : LogGeometry k n B) (c e z : ℂ) : State →L[ℂ] State :=
    globalJ k n z • sndL.smulRight ((1:ℂ),(0:ℂ)) +
    (globalJ k n z * (P k n c z-e)) • fstL.smulRight ((0:ℂ),(1:ℂ))

theorem energyA_apply (e z : ℂ) (v : State) :
    g.energyA c e z v = (globalJ k n z*v.2,globalJ k n z*(P k n c z-e)*v.1) := by
  apply Prod.ext <;> simp [energyA,fstL,sndL,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm]

theorem energyA_joint :
    ContinuousOn (fun p : ℂ × ℂ => g.energyA c p.1 p.2) ((univ : Set ℂ) ×ˢ globalStrip B) := by
  have hj := (globalJ_analytic k n g.Bpos g.reg).continuousOn.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd ((univ : Set ℂ) ×ˢ globalStrip B) (globalStrip B) from fun _ hp => hp.2)
  have hp := (global_potential_holomorphic k n c g.reg).continuousOn.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd ((univ : Set ℂ) ×ˢ globalStrip B) (globalStrip B) from fun _ hp => hp.2)
  exact (hj.smul continuousOn_const).add ((hj.mul (hp.sub continuous_fst.continuousOn)).smul continuousOn_const)

theorem energyA_spatial (e : ℂ) {f : ℂ → State}
    (hf : AnalyticOnNhd ℂ f (globalStrip B)) :
    AnalyticOnNhd ℂ (fun z => g.energyA c e z (f z)) (globalStrip B) := by
  intro z hz
  have hj := globalJ_analytic k n g.Bpos g.reg z hz
  have hp := P_analytic k n c (g.reg hz)
  simp only [energyA_apply]
  exact (hj.mul (analytic_snd (hf z hz))).prod
    ((hj.mul (hp.sub analyticAt_const)).mul (analytic_fst (hf z hz)))

theorem energyA_spectral (z : ℂ) {f : ℂ → State}
    (hf : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℂ (fun e => g.energyA c e z (f e)) univ := by
  intro e he
  simp only [energyA_apply]
  exact (analyticAt_const.mul (analytic_snd (hf e he))).prod
    ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).mul (analytic_fst (hf e he)))

def basisSystem (v : State) : System where
  spatial := globalStrip B
  spatial_open := globalStrip_open B
  spatial_convex := globalStrip_convex B
  spectral := univ
  spectral_open := isOpen_univ
  anchor := 0
  anchor_mem := by simpa using globalStrip_real g.Bpos 0
  initial := fun _ => v
  initial_analytic := analyticOnNhd_const
  A := g.energyA c
  joint_cont := g.energyA_joint c
  spatial_apply := fun e _ _ hf => g.energyA_spatial c e hf
  spectral_apply := fun z _ _ hf => g.energyA_spectral c z hf

def basisState (v : State) (e : ℂ) (x : ℝ) : State :=
  (g.basisSystem c v).solution e (g.generator.U x)

def basis (v : State) (e : ℂ) (x : ℝ) : ℂ := (g.basisState c v e x).1
def basisMom (v : State) (e : ℂ) (x : ℝ) : ℂ := (g.basisState c v e x).2
def energyCoeff (e : ℂ) (x : ℝ) :=
  Parametric.physicalPotential g.generator.scatteringProfile 1 c x-e

theorem basis_spatialState_analytic (v : State) (x : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.basisState c v e x) univ :=
  (g.basisSystem c v).solution_spectral_analytic (globalStrip_real g.Bpos _)

theorem basis_analytic (v : State) (x : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.basis c v e x) univ :=
  fun e he => analytic_fst (g.basis_spatialState_analytic c v x e he)

theorem basisMom_analytic (v : State) (x : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.basisMom c v e x) univ :=
  fun e he => analytic_snd (g.basis_spatialState_analytic c v x e he)

theorem basisState_zero (v : State) (e : ℂ) : g.basisState c v e 0 = v := by
  unfold basisState
  have h : g.generator.U 0 = 0 := g.generator.U_zero
  rw [h,Complex.ofReal_zero]
  exact (g.basisSystem c v).solution_anchor (mem_univ e)

theorem basis_zero (v : State) (e : ℂ) : g.basis c v e 0 = v.1 :=
  congrArg Prod.fst (g.basisState_zero c v e)

theorem basisMom_zero (v : State) (e : ℂ) : g.basisMom c v e 0 = v.2 :=
  congrArg Prod.snd (g.basisState_zero c v e)

theorem basis_jac_real (x : ℝ) : globalJ k n x = (g.generator.D x:ℂ) := by
  rw [globalJ_real k n g.Bpos g.reg,J_real]
  rfl

theorem basis_potential_real (x : ℝ) :
    P k n c x = Parametric.physicalPotential g.generator.scatteringProfile 1 c (g.generator.distance x) := by
  rw [P,scaledV_real k g.hk.le,scaledW_real k g.hk.le]
  simp [Parametric.physicalPotential,generator,Generator.scatteringProfile]

theorem basis_deriv (v : State) (e : ℂ) (x : ℝ) :
    HasDerivAt (g.basis c v e) (g.basisMom c v e x) x := by
  have h := (((deriv_fst ((g.basisSystem c v).solution_deriv (mem_univ e)
    (globalStrip_real g.Bpos (g.generator.U x)))).comp_ofReal).scomp x (g.generator.U_deriv x))
  convert h using 1
  change g.basisMom c v e x = _ • (g.energyA c e (g.generator.U x) (g.basisState c v e x)).1
  rw [energyA_apply,g.basis_jac_real]
  simp only [basisMom,basisState,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (g.generator.D (g.generator.U x):ℂ) ≠ 0 from by exact_mod_cast (g.generator.D_pos _).ne']

theorem basisMom_deriv (v : State) (e : ℂ) (x : ℝ) :
    HasDerivAt (g.basisMom c v e) (g.energyCoeff c e x*g.basis c v e x) x := by
  have h := (((deriv_snd ((g.basisSystem c v).solution_deriv (mem_univ e)
    (globalStrip_real g.Bpos (g.generator.U x)))).comp_ofReal).scomp x (g.generator.U_deriv x))
  convert h using 1
  change g.energyCoeff c e x*g.basis c v e x = _ • (g.energyA c e (g.generator.U x) (g.basisState c v e x)).2
  rw [energyA_apply,g.basis_jac_real,g.basis_potential_real,g.generator.distance_U]
  simp only [energyCoeff,basis,basisState,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (g.generator.D (g.generator.U x):ℂ) ≠ 0 from by exact_mod_cast (g.generator.D_pos _).ne']
  ring

theorem basis_solves (v : State) (e : ℂ) : solvesReal (g.energyCoeff c e) (g.basis c v e) := by
  refine ⟨fun x => (g.basis_deriv c v e x).differentiableAt,?_⟩
  have he : deriv (g.basis c v e) = g.basisMom c v e := funext fun x => (g.basis_deriv c v e x).deriv
  rw [he]
  exact g.basisMom_deriv c v e

theorem energyCoeff_cont (e : ℂ) : Continuous (g.energyCoeff c e) :=
  (Parametric.physicalPotential_cont g.generator.scatteringProfile 1 c).sub continuous_const

theorem energyCoeff_even (e : ℂ) (x : ℝ) : g.energyCoeff c e (-x)=g.energyCoeff c e x := by
  simp [energyCoeff,Parametric.physicalPotential_even]

end M15.Normalized.ComplexGeometry.LogGeometry
