import M15_V607F_ProperSourcePolynomial

/-! Extraction and error control of each radial layer with an
independent inverse-generator truncation in the actual Riccati source.
The coefficient functions still depend on the rescaled ray kernel. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry.RayData
open M15.VolterraCoefficients M15.VolterraRemainder
variable {k : ℝ} {n : ℕ} {c q : ℂ} (d : RayData k n c 0 q)

def mixedProfilePolynomial (a : ℕ → ℂ) (x : ℝ) (L j : ℕ) (t : ℝ) : ℂ[X] :=
  sourcePolynomialCoefficient (volume.restrict (Ioi x))
    (d.riccatiKernel (rayScale (scaledGenerator k d.hk.le n) x)) (d.radialWeight x)
      (d.properSourcePolynomial a x L) L j t

theorem mixedProfilePolynomial_degree (a : ℕ → ℂ) (x : ℝ) (L j : ℕ) (t : ℝ) :
    (d.mixedProfilePolynomial a x L j t).natDegree ≤ (j+1)*L :=
  sourcePolynomialCoefficient_degree _ _ _ _ _ (d.properSourcePolynomial_degree a x L) j t

theorem mixedProfilePolynomial_eval_sum (a : ℕ → ℂ) (x : ℝ) (L j : ℕ) (t : ℝ) (z : ℂ) :
    (d.mixedProfilePolynomial a x L j t).eval z =
      ∑ i ∈ Finset.range ((j+1)*L+1), (d.mixedProfilePolynomial a x L j t).coeff i*z^i :=
  Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (d.mixedProfilePolynomial_degree a x L j t)) z

theorem mixedProfilePolynomial_error (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (hd : d.R ≤ x)
    (hJ : ∀ u ≥ x, ‖Jplus k n (shifted 0 u)‖ ≤ 2*(scaledGenerator k d.hk.le n).D u)
    (L : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hb : ∀ u ≥ x, ‖d.normalizedPotential x u‖ ≤ C)
    (he : ∀ u ≥ x, ‖d.normalizedPotential x u-∑ i ∈ Finset.range (L+1), a i*(u:ℂ)⁻¹^i‖ ≤ ε)
    (j : ℕ) (t : ℝ) (ht : x ≤ t) :
    ‖d.radialProfileCoefficient x j t-(d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)‖ ≤
      catalanLipschitz 1 ((C+∑ i ∈ Finset.range (L+1), ‖a i‖)/3) j*(ε/3) := by
  let g := scaledGenerator k d.hk.le n
  let rho := rayScale g x
  let μ := volume.restrict (Ioi x)
  let K := d.riccatiKernel rho
  let w := d.radialWeight x
  let b := d.riccatiBase x rho
  let p := d.properSourcePolynomial a x L
  let z : ℂ := (x:ℂ)⁻¹
  let b' := fun u => (p u).eval z
  let M := ∑ i ∈ Finset.range (L+1), ‖a i‖
  let B := (C+M)/3
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB : 0 ≤ B := by unfold B; positivity
  have hz : ‖z‖ ≤ 1 := by
    rw [show z=(x:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hx0.le,← one_div]
    exact (div_le_one hx0).mpr hx
  have hK := d.riccatiKernel_meas rho (rayScale_cont g x)
  have hk' := d.riccatiKernel_norm rho (rayScale_pos g hx0) (rayScale_mono g x)
  have hw := d.radialWeight_meas x
  obtain ⟨hwi,hm⟩ := d.radialWeight_mass hx0 hd hJ
  have hs : ∀ᵐ u ∂μ, u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  have hbmeas := d.riccatiBase_meas x rho (rayScale_cont g x)
  have hbB (u : ℝ) (hu : u ∈ Ici x) : ‖b u‖ ≤ B := by
    change x ≤ u at hu
    change ‖d.riccatiBase x rho u‖ ≤ B
    rw [← d.properSource_actual hx0 hd]
    exact (d.properSource_bound hx0 _ (d.normalizedPotential_meas hd) hC hb u hu).trans (by unfold B; linarith)
  have hb'meas : StronglyMeasurable b' := by
    have h := d.properSource_meas x _ (inversePotentialPolynomial_eval_meas a x L z)
    have heq : b' = d.properSource x (fun u => (inversePotentialPolynomial a x L u).eval z) :=
      funext fun u => d.properSourcePolynomial_eval a hx0 L u z
    rw [heq]; exact h
  have hb'B (u : ℝ) (hu : u ∈ Ici x) : ‖b' u‖ ≤ B := by
    change x ≤ u at hu
    change ‖(d.properSourcePolynomial a x L u).eval z‖ ≤ B
    rw [d.properSourcePolynomial_eval a hx0 L]
    exact (d.properSource_bound hx0 _ (inversePotentialPolynomial_eval_meas a x L z) hM
      (fun v _ => inversePotentialPolynomial_eval_bound a hx0 L z hz v) u hu).trans (by unfold B; linarith)
  have hclose : ∀ u ∈ Ici x, ‖b u-b' u‖ ≤ ε/3 := fun u hu =>
    d.properSourcePolynomial_error a hx hd L hC hε hb he u hu
  change ‖radialCoefficient μ K w b j t-(sourcePolynomialCoefficient μ K w p L j t).eval z‖ ≤ _
  rw [sourcePolynomialCoefficient_eval μ K w p L (Ici x) hK hk' hw hwi hs
    (d.properSourcePolynomial_admissible a hx0 L) (d.properSourcePolynomial_degree a x L) z j t]
  exact radialCoefficient_lipschitz μ K w b b' (Ici x) hK hk' hw hwi hs hbmeas hb'meas
    zero_le_one hB (by positivity) hm hbB hb'B hclose j t ht

end M15.Normalized.ComplexGeometry.RayData
