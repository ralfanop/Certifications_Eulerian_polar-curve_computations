import M15_V607H_LogCoefficientPolynomials

/-! The nonlinear radial approximation is evaluated from fixed
polynomials in the inverse logarithm, with log(log distance) left
as an independent coefficient parameter. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem radialCoefficient_congr_on (μ : Measure ℝ) [SFinite μ] (K : ℝ → ℝ → ℂ)
    (w b b' : ℝ → ℂ) (S : Set ℝ) (hS : ∀ᵐ u ∂μ, u∈S) (hb : ∀ u∈S, b u=b' u) :
    ∀ j : ℕ, ∀ s∈S, radialCoefficient μ K w b j s=radialCoefficient μ K w b' j s := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s hs
    cases j with
    | zero => simpa [radialCoefficient_zero] using hb s hs
    | succ j =>
      rw [radialCoefficient_succ,radialCoefficient_succ]
      unfold applyKernel
      apply integral_congr_ae
      filter_upwards [hS] with u hu
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_antidiagonal.mp hi
      rw [ih i.1 (by omega) u hu,ih i.2 (by omega) u hu]

end M15.VolterraCoefficients
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def fixedLogRadialPolynomial (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L : ℝ)
    (j : ℕ) (s : ℝ) : ℂ[X] :=
  sourcePolynomialCoefficient (volume.restrict (Ioi (1:ℝ))) fixedKernel fixedWeight
    (fixedLogSourcePolynomial p N L) N j s

theorem fixedLogRadialPolynomial_degree (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L : ℝ)
    (j : ℕ) (s : ℝ) : (fixedLogRadialPolynomial p N L j s).natDegree ≤ (j+1)*N :=
  sourcePolynomialCoefficient_degree _ _ _ _ _ (fixedLogSourcePolynomial_degree p N L) j s

theorem fixedLogRadialPolynomial_eval_sum (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (L : ℝ)
    (j : ℕ) (s : ℝ) (z : ℂ) :
    (fixedLogRadialPolynomial p N L j s).eval z =
      ∑ m ∈ Finset.range ((j+1)*N+1), (fixedLogRadialPolynomial p N L j s).coeff m*z^m :=
  Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (fixedLogRadialPolynomial_degree p N L j s)) z

theorem fixedLogRadialPolynomial_eval (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (ell : ℝ)
    (j : ℕ) {s : ℝ} (hs : 1≤s) :
    (fixedLogRadialPolynomial p N (Real.log ell) j s).eval ((ell:ℂ)⁻¹) =
      fixedRadialCoefficient (fun v => p.partialSum N (movingLogInputs ell v)) j s := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  unfold fixedLogRadialPolynomial fixedRadialCoefficient
  rw [sourcePolynomialCoefficient_eval μ fixedKernel fixedWeight _ N (Ici 1)
    fixedKernel_meas fixedKernel_norm fixedWeight_meas fixedWeight_mass.1 hset
    (fixedLogSourcePolynomial_admissible p N (Real.log ell))
    (fixedLogSourcePolynomial_degree p N (Real.log ell))]
  exact radialCoefficient_congr_on μ fixedKernel fixedWeight _ _ (Ici 1) hset
    (fun _ hu => fixedLogSourcePolynomial_eval p N ell hu) j s hs

theorem actual_log_radial_polynomial {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ N : ℕ, ∃ X : ℝ, 1≤X ∧ ∃ H : ℕ→ℝ, (∀ j, 0≤H j) ∧
        ∀ x ≥ X, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
          ∀ j : ℕ, ∀ s ≥ 1, ‖fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s -
            (fixedLogRadialPolynomial p N (Real.log (Real.log ((scaledGenerator k hk.le n).distance x))) j s).eval
              ((Real.log ((scaledGenerator k hk.le n).distance x):ℂ)⁻¹)‖ ≤
          H j*(Real.log (Real.log ((scaledGenerator k hk.le n).distance x))/Real.log ((scaledGenerator k hk.le n).distance x))^N := by
  obtain ⟨p,hp,h⟩ := actual_moving_log_radial hk hn c
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨X,hX,H,hH,hN⟩ := h N
  refine ⟨X,hX,H,hH,fun x hx d hd j s hs => ?_⟩
  rw [fixedLogRadialPolynomial_eval p N _ j hs]
  exact hN x hx d hd j s hs

end M15.Normalized.ComplexGeometry
