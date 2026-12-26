import M15_V607F_CatalanConvergence

/-! The actual Picard limit agrees with its convergent stabilized radial
series whenever the geometric majorant is contractive, without
interchanging an infinite integral and series. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter MeasureTheory Topology Polynomial
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)
variable (s : Set ℝ)
variable (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
variable (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
include hK hk hw hwi hs

theorem polynomialPicard_geometric_tail (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (z : ℂ) (hz : 4*A*B*‖z‖ < 1)
    (N : ℕ) (t : ℝ) (ht : t ∈ s) :
    ‖(polynomialPicard μ K w b N t).eval z-radialTruncation μ K w b N z t‖ ≤
      B*(4*A*B*‖z‖)^(N+1)/(1-4*A*B*‖z‖) := by
  let p := polynomialPicard μ K w b N t
  let D := picardDegree N
  let r := 4*A*B*‖z‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hsG := hasSum_geometric_of_norm_lt_one (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr])
  have hD := picardDegree_ge N
  have he : D+1=(N+1)+(D-N) := by dsimp [D]; omega
  have hhead : (∑ j ∈ Finset.range (N+1), p.coeff j*z^j) = radialTruncation μ K w b N z t := by
    unfold radialTruncation
    apply Finset.sum_congr rfl; intro j hj
    rw [polynomialPicard_stable μ K w b (show j ≤ N by have := Finset.mem_range.mp hj; omega) t]
    rfl
  have hcoeff (j : ℕ) : ‖p.coeff j*z^j‖ ≤ B*r^j := by
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right ((polynomialPicard_catalan_bound μ K w b s hK hk hw hwi hs
      hb hA hB hm hbase N j t ht).trans (catalanBound_geometric hA hB j)) (by positivity)).trans_eq ?_
    unfold r; rw [mul_pow]; ring
  change ‖p.eval z-radialTruncation μ K w b N z t‖ ≤ B*r^(N+1)/(1-r)
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < D+1 from Nat.lt_succ_of_le (polynomialPicard_degree μ K w b N t)),
    he,Finset.sum_range_add,hhead,add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.range (D-N), ‖p.coeff (N+1+i)*z^(N+1+i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (D-N), B*r^(N+1+i) := Finset.sum_le_sum fun i _ => hcoeff _
    _ = (B*r^(N+1))*(∑ i ∈ Finset.range (D-N), r^i) := by simp only [pow_add,mul_assoc,Finset.mul_sum]
    _ ≤ (B*r^(N+1))*(1-r)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hsG.tsum_eq]
      exact hsG.summable.sum_le_tsum _ (fun i _ => pow_nonneg hr i)
    _ = _ := by ring

theorem radialTruncation_tendsto_picard (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (z : ℂ) (hz : 4*A*B*‖z‖ < 1) (t : ℝ) (ht : t ∈ s) :
    Tendsto (fun N : ℕ => ‖quadraticPicard μ K (fun u => z*w u) b N t-radialTruncation μ K w b N z t‖)
      atTop (𝓝 0) := by
  let r := 4*A*B*‖z‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hz).const_mul (B*r/(1-r))
  simp only [mul_zero] at hp
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp
  refine Eventually.of_forall fun N => ?_
  rw [← polynomialPicard_eval μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩ z N t]
  exact (polynomialPicard_geometric_tail μ K w b s hK hk hw hwi hs hb hA hB hm hbase z hz N t ht).trans_eq
    (by change B*r^(N+1)/(1-r)=B*r/(1-r)*r^N; rw [pow_succ]; ring)

theorem radialSeries_eq_picard_limit (hb : StronglyMeasurable b) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ u ∈ s, ‖b u‖ ≤ B) (z : ℂ) (hz : 4*A*B*‖z‖ < 1) (t : ℝ) (ht : t ∈ s)
    (v : ℂ) (hv : Tendsto (fun N : ℕ => quadraticPicard μ K (fun u => z*w u) b N t) atTop (𝓝 v)) :
    HasSum (fun j : ℕ => radialCoefficient μ K w b j t*z^j) v := by
  have hsum := radialCoefficient_summable μ K w b s hK hk hw hwi hs hb hA hB hm hbase z hz t ht
  have htail := radialTruncation_tendsto_picard μ K w b s hK hk hw hwi hs hb hA hB hm hbase z hz t ht
  have hdiff : Tendsto (fun N : ℕ => quadraticPicard μ K (fun u => z*w u) b N t-
      radialTruncation μ K w b N z t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htail
  have htr := hv.sub hdiff
  simp only [sub_zero,sub_sub_cancel] at htr
  have hsum' := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun N : ℕ => radialTruncation μ K w b N z t) atTop (𝓝 (∑' j : ℕ, radialCoefficient μ K w b j t*z^j)) at hsum'
  have h := tendsto_nhds_unique hsum' htr
  rw [← h]
  exact hsum.hasSum

end M15.VolterraCoefficients
