import M15_V590P_EnergyBasis

noncomputable section
set_option maxHeartbeats 850000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.CentralODE M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def evenBasis (e : ℂ) := g.basis c (1,0) e
def oddBasis (e : ℂ) := g.basis c (0,1) e

theorem evenBasis_zero (e : ℂ) : g.evenBasis c e 0=1 := g.basis_zero c (1,0) e
theorem oddBasis_zero (e : ℂ) : g.oddBasis c e 0=0 := g.basis_zero c (0,1) e
theorem evenBasis_deriv_zero (e : ℂ) : deriv (g.evenBasis c e) 0=0 :=
  ((g.basis_deriv c (1,0) e 0).deriv).trans (g.basisMom_zero c (1,0) e)
theorem oddBasis_deriv_zero (e : ℂ) : deriv (g.oddBasis c e) 0=1 :=
  ((g.basis_deriv c (0,1) e 0).deriv).trans (g.basisMom_zero c (0,1) e)
theorem evenBasis_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun e => g.evenBasis c e x) univ :=
  g.basis_analytic c (1,0) x
theorem oddBasis_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun e => g.oddBasis c e x) univ :=
  g.basis_analytic c (0,1) x

theorem evenBasis_solves (e : ℂ) : solvesReal (g.energyCoeff c e) (g.evenBasis c e) :=
  g.basis_solves c (1,0) e
theorem oddBasis_solves (e : ℂ) : solvesReal (g.energyCoeff c e) (g.oddBasis c e) :=
  g.basis_solves c (0,1) e

theorem solves_reflect_energy (e : ℂ) {f : ℝ → ℂ} (hf : solvesReal (g.energyCoeff c e) f) :
    solvesReal (g.energyCoeff c e) (fun x => f (-x)) := by
  convert solvesReal_reflect hf using 1
  funext x
  exact (g.energyCoeff_even c e x).symm

theorem reflect_deriv_zero {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    deriv (fun x => f (-x)) 0 = -deriv f 0 := by
  simpa using ((hf (-(0:ℝ))).hasDerivAt.scomp 0 (hasDerivAt_neg 0)).deriv

theorem evenBasis_parity (e : ℂ) (x : ℝ) : g.evenBasis c e (-x)=g.evenBasis c e x := by
  have h := g.evenBasis_solves c e
  have hu := initial_unique (g.energyCoeff_cont c e) (g.solves_reflect_energy c e h) h
    (a:=0) (by simp) (by rw [reflect_deriv_zero h.1,g.evenBasis_deriv_zero,neg_zero])
  exact congrFun hu x

theorem oddBasis_parity (e : ℂ) (x : ℝ) : g.oddBasis c e (-x)= -g.oddBasis c e x := by
  have h := g.oddBasis_solves c e
  have hu := initial_unique (g.energyCoeff_cont c e) (g.solves_reflect_energy c e h) (solvesReal_smul h (-1))
    (a:=0) (by simp [g.oddBasis_zero]) (by rw [reflect_deriv_zero h.1,((h.1 0).hasDerivAt.const_mul (-1)).deriv,g.oddBasis_deriv_zero,mul_one])
  simpa using congrFun hu x

theorem solves_basis_linear (e a b : ℂ) :
    solvesReal (g.energyCoeff c e) (fun x => a*g.evenBasis c e x+b*g.oddBasis c e x) := by
  have h := solvesReal_smul (g.evenBasis_solves c e) a
  have j := solvesReal_smul (g.oddBasis_solves c e) (-b)
  convert solvesReal_sub h j using 1
  funext x
  ring

theorem basis_expansion (e : ℂ) {f : ℝ → ℂ} (hf : solvesReal (g.energyCoeff c e) f) (x : ℝ) :
    f x = f 0*g.evenBasis c e x+deriv f 0*g.oddBasis c e x := by
  have h := g.evenBasis_solves c e
  have j := g.oddBasis_solves c e
  have hu := initial_unique (g.energyCoeff_cont c e) hf (g.solves_basis_linear c e (f 0) (deriv f 0))
    (a:=0) (by simp [g.evenBasis_zero,g.oddBasis_zero]) ?_
  · exact congrFun hu x
  rw [(((h.1 0).hasDerivAt.const_mul (f 0)).add ((j.1 0).hasDerivAt.const_mul (deriv f 0))).deriv,
    g.evenBasis_deriv_zero,g.oddBasis_deriv_zero,mul_zero,mul_one,zero_add]

def centerA (ζ : ℂ) := g.rightProper c ζ 0
def centerB (ζ : ℂ) := g.rightMom c ζ 0
def energy (ζ : ℂ) := (Complex.exp ζ)^2

theorem centerA_analytic : AnalyticOnNhd ℂ (g.centerA c) univ := g.right_entire c 0
theorem centerB_analytic : AnalyticOnNhd ℂ (g.centerB c) univ :=
  fun ζ hζ => analytic_snd (g.stateProper_spectral c 0 ζ hζ)

theorem W_center (ζ : ℂ) : g.W c ζ = 2*g.centerA c ζ*g.centerB c ζ := by
  unfold W centerA centerB rightProper rightMom
  rw [g.generator.U_zero,Complex.ofReal_zero]

theorem right_basis_expansion (ζ : ℂ) (x : ℝ) :
    g.rightProper c ζ x = g.centerA c ζ*g.evenBasis c (energy ζ) x+
      g.centerB c ζ*g.oddBasis c (energy ζ) x := by
  have h := g.basis_expansion c (energy ζ) (g.rightProper_solves c ζ) x
  rw [(g.rightProper_deriv c ζ 0).deriv] at h
  exact h

theorem left_basis_expansion (ζ : ℂ) (x : ℝ) :
    g.leftProper c ζ x = g.centerA c ζ*g.evenBasis c (energy ζ) x-
      g.centerB c ζ*g.oddBasis c (energy ζ) x := by
  rw [g.leftProper_reflect,g.right_basis_expansion,g.evenBasis_parity,g.oddBasis_parity]
  ring

end M15.Normalized.ComplexGeometry.LogGeometry
