import M15_V574H_TailJacobian

/-! Wronskian conservation for the exact complex geometric differential
equation. The normalized Wronskian divides by the spatial Jacobian;
its vanishing is unchanged by either nonsingular coordinate branch. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def wronskian (f g : ℂ → ℂ) (z : ℂ) :=
    f z*deriv g z-deriv f z*g z

def spatialWronskian (D f g : ℂ → ℂ) (z : ℂ) := wronskian f g z/D z

theorem wronskian_deriv {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    HasDerivAt (wronskian f g) (f z*deriv (deriv g) z-deriv (deriv f) z*g z) z := by
  have hh := (hf.differentiableAt.hasDerivAt.mul hg.deriv.differentiableAt.hasDerivAt).sub
    (hf.deriv.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt)
  apply hh.congr_deriv
  ring

def solves (k : ℝ) (n : ℕ) (c q : ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
    deriv (deriv f) z - H1 k n z * H2 k n z / S k n z * deriv f z =
      S k n z * (P k n c z-q^2)*f z

theorem wronskian_log_deriv (k : ℝ) (n : ℕ) (c q : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfs : solves k n c q f z) (hgs : solves k n c q g z) :
    HasDerivAt (wronskian f g) (H1 k n z * H2 k n z / S k n z * wronskian f g z) z := by
  apply (wronskian_deriv hf hg).congr_deriv
  unfold solves at hfs hgs
  unfold wronskian
  linear_combination f z * hgs - g z * hfs

theorem spatialWronskian_zero_iff (D f g : ℂ → ℂ) {z : ℂ} (hD : D z ≠ 0) :
    spatialWronskian D f g z = 0 ↔ wronskian f g z = 0 := by
  simp [spatialWronskian,div_eq_zero_iff,hD]

theorem spatialWronskian_conserved (k : ℝ) (n : ℕ) (c q : ℂ) {D f g : ℂ → ℂ}
    {z : ℂ} (hD : AnalyticAt ℂ D z) (hd : D z ≠ 0)
    (hsq : D z^2 = S k n z) (hd' : D z * deriv D z = H1 k n z*H2 k n z)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfs : solves k n c q f z) (hgs : solves k n c q g z) :
    HasDerivAt (spatialWronskian D f g) 0 z := by
  have h := (wronskian_log_deriv k n c q hf hg hfs hgs).div hD.differentiableAt.hasDerivAt hd
  apply h.congr_deriv
  rw [← hsq,← hd']
  field_simp [hd]
  ring

theorem core_spatialWronskian_conserved (k : ℝ) (n : ℕ) (c q : ℂ) {f g : ℂ → ℂ}
    {z : ℂ} (hz : z ∈ jacDomain k n) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfs : solves k n c q f z) (hgs : solves k n c q g z) :
    HasDerivAt (spatialWronskian (J k n) f g) 0 z :=
  spatialWronskian_conserved k n c q (J_analytic k n hz) (J_ne k n hz)
    (J_sq k n z) (J_deriv_identity k n hz) hf hg hfs hgs

theorem Jplus_deriv_identity (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    Jplus k n z * deriv (Jplus k n) z = H1 k n z*H2 k n z := by
  have he : (fun w : ℂ => Jplus k n w^2) =ᶠ[𝓝 z] S k n := by
    filter_upwards [(outer_open k n).mem_nhds hz] with w hw
    exact Jplus_sq k n hw
  have hh := ((Jplus_analytic k n hz).differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq he.symm
  have hh' := hh.unique (S_deriv k n z)
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] at hh'
  linear_combination hh'/2

theorem tail_spatialWronskian_conserved (k : ℝ) (n : ℕ) (c q : ℂ) {f g : ℂ → ℂ}
    {z : ℂ} (hz : z ∈ outer k n) (hr : z ∈ regular k n)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfs : solves k n c q f z) (hgs : solves k n c q g z) :
    HasDerivAt (spatialWronskian (Jplus k n) f g) 0 z :=
  spatialWronskian_conserved k n c q (Jplus_analytic k n hz) (Jplus_ne k n hz hr)
    (Jplus_sq k n hz) (Jplus_deriv_identity k n hz) hf hg hfs hgs

end M15.Normalized.ComplexGeometry
