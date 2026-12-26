import M15_V590M_PhysicalResponse

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology MeasureTheory
open scoped ContDiff
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem classical_weakDerivative {f df : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hdf : MemLp df 2 volume) (hcont : Continuous df)
    (hder : ∀ x, HasDerivAt f (df x) x) :
    WeakDerivativeC (hf.toLp f) (hdf.toLp df) := by
  apply (weakDerivativeC_iff_distribution _ _).mpr
  intro g hg hgs
  have hdc := hg.continuous_deriv (by simp)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hip := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x => (hg.differentiable (by simp) x).hasDerivAt) hder
    ((hg.continuous.mul hcont).integrable_of_hasCompactSupport hgs.mul_right)
    ((hdc.mul hfc).integrable_of_hasCompactSupport hgs.deriv.mul_right)
    ((hg.continuous.mul hfc).integrable_of_hasCompactSupport hgs.mul_right)
  have he1 : (∫ x, g x*hdf.toLp df x) = ∫ x, g x*df x := by
    apply integral_congr_ae
    filter_upwards [hdf.coeFn_toLp] with x hx
    rw [hx]
  have he2 : (∫ x, deriv g x*hf.toLp f x) = ∫ x, deriv g x*f x := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [he1,he2,hip,neg_add_cancel]

theorem response_closed_graph {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hfLp : MemLp f 2 volume) {T : ℝ}
    (hu : MemLp (d.response q (-T) T f) 2 volume)
    (hdu : MemLp (d.responseMom q (-T) T f) 2 volume) :
    ∃ u : d.physicalH.domain,
      (fun x => (u.val : HC) x) =ᵐ[volume] d.response q (-T) T f ∧
      d.physicalH u - q^2 • u.val = hfLp.toLp f := by
  let U := d.response q (-T) T f
  let V := d.responseMom q (-T) T f
  let Z := fun x => d.coeff q x * U x - f x
  have hZc : Continuous Z := (d.coeff_cont q |>.mul (continuous_iff_continuousAt.mpr fun x => (d.response_deriv hq hf (-T) T x).continuousAt)).sub hf
  have hZ : MemLp Z 2 volume := by
    have hpot : MemLp (fun x => Parametric.physicalPotential d.generator.scatteringProfile 1 c x*U x) 2 volume := by
      apply (Lp.memLp (d.potentialCLM (hu.toLp U))).ae_eq
      filter_upwards [d.potentialCLM_ae (hu.toLp U),hu.coeFn_toLp] with x hp hx
      rw [hp]
      change (hu.toLp U) x = U x at hx
      rw [hx]
    have hqU := hu.const_smul (q^2)
    have h := (hpot.sub hqU).sub hfLp
    apply h.ae_eq
    exact ae_of_all _ fun x => by unfold Z coeff; simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have h1 : WeakDerivativeC (hu.toLp U) (hdu.toLp V) := classical_weakDerivative hu hdu
    (continuous_iff_continuousAt.mpr fun x => (d.responseMom_deriv hq hn hf (-T) T x).continuousAt) (d.response_deriv hq hf (-T) T)
  have h2 : WeakDerivativeC (hdu.toLp V) (hZ.toLp Z) := classical_weakDerivative hdu hZ hZc (d.responseMom_deriv hq hn hf (-T) T)
  have hdomain : hu.toLp U ∈ d.physicalH.domain := by
    change hu.toLp U ∈ (d.physicalH.domain : Set HC)
    rw [d.physicalH_domain]
    exact ⟨hdu.toLp V,hZ.toLp Z,h1,h2⟩
  let u : d.physicalH.domain := ⟨hu.toLp U,hdomain⟩
  refine ⟨u,hu.coeFn_toLp,?_⟩
  rw [d.physicalH_weak u _ _ h1 h2]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (-(hZ.toLp Z)+d.potentialCLM u.val) (q^2 • u.val),
    Lp.coeFn_add (-(hZ.toLp Z)) (d.potentialCLM u.val),
    Lp.coeFn_neg (hZ.toLp Z),hZ.coeFn_toLp,d.potentialCLM_ae u.val,
    Lp.coeFn_smul (q^2) u.val,hu.coeFn_toLp,hfLp.coeFn_toLp] with x hs ha hneg hzx hp hqv hux hfx
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [hs,ha,hneg,hzx,hp,hqv,hfx]
  change (u.val : HC) x = U x at hux
  rw [hux]
  unfold Z coeff
  ring

end M15.Normalized.ComplexGeometry.CentralData
