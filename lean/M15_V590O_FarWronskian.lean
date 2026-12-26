import M15_V590O_FarTransport

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry.FarChart
open M15.CentralODE M15.SpatialContinuation
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
variable {k : ℝ} {n : ℕ} {c : ℂ} {B : ℝ} {D : Set ℂ}
variable (d : FarChart k n c B D)

def generator := scaledGenerator k d.band.hk.le n

theorem jac_real (x : ℝ) : globalJ k n x = (d.generator.D x:ℂ) := by
  rw [globalJ_real k n d.Bpos d.reg,J_real]
  rfl

theorem potential_real (x : ℝ) :
    P k n c x = Parametric.physicalPotential d.generator.scatteringProfile 1 c (d.generator.distance x) := by
  rw [P,scaledV_real k d.band.hk.le,scaledW_real k d.band.hk.le]
  simp [Parametric.physicalPotential,generator,Generator.scatteringProfile]

def left (q z : ℂ) : State := ((d.rightState q (-z)).1,-(d.rightState q (-z)).2)

theorem neg_global {z : ℂ} (hz : z ∈ globalStrip B) : -z ∈ globalStrip B := by
  simpa [globalStrip] using hz

theorem left_spectral {z : ℂ} (hz : z ∈ globalStrip B) :
    AnalyticOnNhd ℂ (fun q => d.left q z) D := by
  intro q hq
  have h := d.rightState_spectral (neg_global hz) q hq
  exact (analytic_fst h).prod (analytic_snd h).neg

theorem left_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.left q) (centralA k n c q z (d.left q z)) z := by
  have h := (d.rightState_deriv hq (neg_global hz)).scomp z (hasDerivAt_neg z)
  have h1 := deriv_fst h
  have h2 := (deriv_snd h).neg
  convert h1.prodMk h2 using 1
  simp [centralA_apply,left,globalJ_even k n d.Bpos d.reg hz,P_even,smul_eq_mul,
    Function.comp_def]

def rightProper (q : ℂ) (x : ℝ) : ℂ := (d.rightState q (d.generator.U x)).1
def rightMom (q : ℂ) (x : ℝ) : ℂ := (d.rightState q (d.generator.U x)).2
def leftProper (q : ℂ) (x : ℝ) : ℂ := (d.left q (d.generator.U x)).1
def leftMom (q : ℂ) (x : ℝ) : ℂ := (d.left q (d.generator.U x)).2

def coeff (q : ℂ) (x : ℝ) : ℂ :=
    Parametric.physicalPotential d.generator.scatteringProfile 1 c x-q^2

theorem coeff_cont (q : ℂ) : Continuous (d.coeff q) :=
  (Parametric.physicalPotential_cont d.generator.scatteringProfile 1 c).sub continuous_const

theorem rightProper_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.rightProper q) (d.rightMom q x) x := by
  have h := (((deriv_fst (d.rightState_deriv hq (globalStrip_real d.Bpos (d.generator.U x)))).comp_ofReal).scomp x
    (d.generator.U_deriv x))
  convert h using 1
  rw [centralA_apply,d.jac_real]
  simp only [rightMom,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (d.generator.D (d.generator.U x):ℂ) ≠ 0 from by exact_mod_cast (d.generator.D_pos _).ne']

theorem rightMom_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.rightMom q) (d.coeff q x*d.rightProper q x) x := by
  have h := (((deriv_snd (d.rightState_deriv hq (globalStrip_real d.Bpos (d.generator.U x)))).comp_ofReal).scomp x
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

def globalW (q z : ℂ) : ℂ := (d.left q z).1*(d.rightState q z).2-(d.left q z).2*(d.rightState q z).1

theorem globalW_deriv {q z : ℂ} (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    HasDerivAt (d.globalW q) 0 z := by
  have hr := d.rightState_deriv hq hz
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
  have hr := d.rightState_spectral hz q hq
  have hl := d.left_spectral hz q hq
  exact ((analytic_fst hl).mul (analytic_snd hr)).sub ((analytic_snd hl).mul (analytic_fst hr))

theorem W_proper {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    realWronskian (d.leftProper q) (d.rightProper q) x = d.W q := by
  rw [realWronskian,(d.leftProper_deriv hq x).deriv,(d.rightProper_deriv hq x).deriv]
  exact d.globalW_constant hq (globalStrip_real d.Bpos (d.generator.U x))


end M15.Normalized.ComplexGeometry.FarChart
