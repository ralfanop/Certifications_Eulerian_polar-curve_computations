import M15_V590L_CentralMatching

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.CentralODE M15.SpatialContinuation
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def generator := scaledGenerator k d.band.hk.le n

theorem jac_real (x : ℝ) : globalJ k n x = (d.generator.D x:ℂ) := by
  rw [globalJ_real k n d.Bpos d.regularity,J_real]
  rfl

theorem potential_real (x : ℝ) :
    P k n c x = Parametric.physicalPotential d.generator.scatteringProfile 1 c (d.generator.distance x) := by
  rw [P,scaledV_real k d.band.hk.le,scaledW_real k d.band.hk.le]
  simp [Parametric.physicalPotential,generator,Generator.scatteringProfile]

def rightProper (q : ℂ) (x : ℝ) : ℂ := (d.right q (d.generator.U x)).1
def rightMom (q : ℂ) (x : ℝ) : ℂ := (d.right q (d.generator.U x)).2
def leftProper (q : ℂ) (x : ℝ) : ℂ := (d.left q (d.generator.U x)).1
def leftMom (q : ℂ) (x : ℝ) : ℂ := (d.left q (d.generator.U x)).2

def coeff (q : ℂ) (x : ℝ) : ℂ :=
    Parametric.physicalPotential d.generator.scatteringProfile 1 c x-q^2

theorem coeff_cont (q : ℂ) : Continuous (d.coeff q) :=
  (Parametric.physicalPotential_cont d.generator.scatteringProfile 1 c).sub continuous_const

theorem rightProper_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.rightProper q) (d.rightMom q x) x := by
  have h := (((deriv_fst (d.right_deriv hq (globalStrip_real d.Bpos (d.generator.U x)))).comp_ofReal).scomp x
    (d.generator.U_deriv x))
  convert h using 1
  rw [centralA_apply,d.jac_real]
  simp only [rightMom,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (d.generator.D (d.generator.U x):ℂ) ≠ 0 from by exact_mod_cast (d.generator.D_pos _).ne']

theorem rightMom_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.rightMom q) (d.coeff q x*d.rightProper q x) x := by
  have h := (((deriv_snd (d.right_deriv hq (globalStrip_real d.Bpos (d.generator.U x)))).comp_ofReal).scomp x
    (d.generator.U_deriv x))
  convert h using 1
  rw [centralA_apply,d.jac_real,d.potential_real,d.generator.distance_U]
  simp only [coeff,rightProper,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (d.generator.D (d.generator.U x):ℂ) ≠ 0 from by exact_mod_cast (d.generator.D_pos _).ne']
  ring

theorem rightProper_solves {q : ℂ} (hq : q ∈ D) : solvesReal (d.coeff q) (d.rightProper q) := by
  refine ⟨fun x => (d.rightProper_deriv hq x).differentiableAt,?_⟩
  have he : deriv (d.rightProper q) = d.rightMom q :=
    funext fun x => (d.rightProper_deriv hq x).deriv
  rw [he]
  exact d.rightMom_deriv hq

theorem leftProper_reflect (q : ℂ) (x : ℝ) : d.leftProper q x = d.rightProper q (-x) := by
  simp [leftProper,rightProper,left,d.generator.U_odd]

theorem leftMom_reflect (q : ℂ) (x : ℝ) : d.leftMom q x = -d.rightMom q (-x) := by
  simp [leftMom,rightMom,left,d.generator.U_odd]

theorem leftProper_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.leftProper q) (d.leftMom q x) x := by
  have he : d.leftProper q = fun x => d.rightProper q (-x) := funext (d.leftProper_reflect q)
  rw [he,d.leftMom_reflect]
  simpa using (d.rightProper_deriv hq (-x)).scomp x (hasDerivAt_neg x)

theorem leftProper_solves {q : ℂ} (hq : q ∈ D) : solvesReal (d.coeff q) (d.leftProper q) := by
  have he : d.leftProper q = fun x => d.rightProper q (-x) := funext (d.leftProper_reflect q)
  rw [he]
  have h := solvesReal_reflect (d.rightProper_solves hq)
  have hc : (fun x => d.coeff q (-x)) = d.coeff q := by
    ext x
    simp [coeff,Parametric.physicalPotential_even]
  rwa [hc] at h

theorem rightProper_matches {w : UpperWave} (hw : w.q ∈ D)
    (hy0 : 0 ≤ d.y) {T : ℝ} (hT : 0 < T) (hyT : d.y < T)
    (hp : ∀ v ∈ Icc 0 T, 0 < (w.q*phase k n v).im) :
    d.rightProper w.q = rightJost w d.generator.scatteringProfile 1 c := by
  obtain ⟨X,hX⟩ := d.right_matches_real_tail hw hy0 hT hyT hp
  have he := hX (X+1) (by linarith)
  let t := d.generator.distance (X+1)
  have h := initial_unique (d.coeff_cont w.q) (d.rightProper_solves hw)
    (show solvesReal (d.coeff w.q) (rightJost w d.generator.scatteringProfile 1 c) from
      ⟨fun x => (rightJost_deriv w d.generator.scatteringProfile 1 c x).differentiableAt,
      rightJost_ode w d.generator.scatteringProfile 1 c⟩) (a:=t)
  apply h
  · rw [rightProper,show d.generator.U t = X+1 from d.generator.U_distance _]
    exact congrArg Prod.fst he
  · rw [(d.rightProper_deriv hw t).deriv]
    rw [rightMom,show d.generator.U t = X+1 from d.generator.U_distance _]
    exact congrArg Prod.snd he

theorem leftProper_matches {w : UpperWave} (hw : w.q ∈ D)
    (hy0 : 0 ≤ d.y) {T : ℝ} (hT : 0 < T) (hyT : d.y < T)
    (hp : ∀ v ∈ Icc 0 T, 0 < (w.q*phase k n v).im) :
    d.leftProper w.q = leftJost w d.generator.scatteringProfile 1 c := by
  funext x
  rw [d.leftProper_reflect,d.rightProper_matches hw hy0 hT hyT hp,leftJost]

def globalW (q z : ℂ) : ℂ := (d.left q z).1*(d.right q z).2-(d.left q z).2*(d.right q z).1

theorem globalW_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.globalW q) 0 z := by
  have hr := d.right_deriv hq hz
  have hl := d.left_deriv hq hz
  convert ((deriv_fst hl).mul (deriv_snd hr)).sub ((deriv_snd hl).mul (deriv_fst hr)) using 1
  simp only [centralA_apply]
  ring

theorem globalW_constant {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    d.globalW q z = d.globalW q 0 :=
  (globalStrip_open B).eqOn_of_deriv_eq (globalStrip_preconnected B)
    (f:=d.globalW q) (g:=fun _ => d.globalW q 0)
    (fun w hw => (d.globalW_deriv hq hw).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun w hw => by rw [(d.globalW_deriv hq hw).deriv,deriv_const])
    (by simpa using globalStrip_real d.Bpos 0) rfl hz

def W (q : ℂ) : ℂ := d.globalW q 0

theorem W_analytic : AnalyticOnNhd ℂ d.W D := by
  intro q hq
  have hz : (0:ℂ) ∈ globalStrip B := by simpa using globalStrip_real d.Bpos 0
  have hr := d.right_spectral hz q hq
  have hl := d.left_spectral hz q hq
  exact ((analytic_fst hl).mul (analytic_snd hr)).sub ((analytic_snd hl).mul (analytic_fst hr))

theorem W_proper {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    realWronskian (d.leftProper q) (d.rightProper q) x = d.W q := by
  rw [realWronskian,(d.leftProper_deriv hq x).deriv,(d.rightProper_deriv hq x).deriv]
  exact d.globalW_constant hq (globalStrip_real d.Bpos (d.generator.U x))

theorem W_physical {w : UpperWave} (hw : w.q ∈ D)
    (hy0 : 0 ≤ d.y) {T : ℝ} (hT : 0 < T) (hyT : d.y < T)
    (hp : ∀ v ∈ Icc 0 T, 0 < (w.q*phase k n v).im) :
    d.W w.q = 2*I*w.q*determinant w d.generator.scatteringProfile 1 c := by
  rw [← d.W_proper hw 0,d.leftProper_matches hw hy0 hT hyT hp,d.rightProper_matches hw hy0 hT hyT hp]
  exact wronskian_identity w d.generator.scatteringProfile 1 c 0

end M15.Normalized.ComplexGeometry.CentralData
