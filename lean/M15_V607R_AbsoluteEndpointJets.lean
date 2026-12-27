import M15_V607R_ActualRadialJets

/-! The canonical separated coefficients evaluate at the actual moving
endpoint. The exceptional coupling has exactly the previously identified
leading inverse-log layer, and mixed radial/logarithmic errors are controlled
independently at every fixed pair of truncation orders. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)
include m

theorem absolute_endpoint_layers :
    ∃ A : ℕ→ℕ→ℂ[X], ∀ i,
      (∀ l, (A i l).natDegree≤l) ∧
      HasLogLayers (fun ell => m.actualSheetRadialEndpoint (logarithmicRayPoint g.hk n ell) i) (A i) ∧
      ∀ L : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ᶠ ell in atTop,
        ‖m.actualSheetRadialEndpoint (logarithmicRayPoint g.hk n ell) i-
          logLayerSum (A i) L ell‖≤C*(logRate ell)^(L+1) := by
  obtain ⟨Q,hQ⟩ := m.actualRadial_absolute_jets
  refine ⟨fun i l => Q i l 1,fun i => ⟨fun l => (hQ i).1.1 l 1,?_,fun L => ?_⟩⟩
  · intro L
    apply ((hQ i).2.scalar_layers (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl) L).congr'
    filter_upwards [(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_gt_atTop m.cutoff)] with ell hc
    rw [actualSheetRadialEndpoint,dif_pos hc,
      (m.ray hc).sheetRescaledRadial_center (hk:=g.hk) (m.pos_of_cutoff hc) (m.ray_R_lt hc).le]
  · obtain ⟨C,p,hC,hb⟩ := (hQ i).2 (L+1)
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_gt_atTop m.cutoff)] with ell hb hc
    have hh := hb 1 (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)
    rw [actualSheetRadialEndpoint,dif_pos hc,
      (m.ray hc).sheetRescaledRadial_center (hk:=g.hk) (m.pos_of_cutoff hc) (m.ray_R_lt hc).le]
    simpa [logJetSum,logJetTerm,logLayerSum] using hh

theorem exceptional_absolute_radial_layers {g : LogGeometry k n B}
    (m : MovingFamily g (1/2) j) (i : ℕ) {s : ℝ} (hs : 1≤s) :
    ∃! A : ℕ→ℂ[X], (∀ l,(A l).natDegree≤l) ∧
      HasLogLayers (fun ell => sheetRadialCoefficient g.hk n (1/2) (turnShift k n j)
        (logarithmicRayPoint g.hk n ell) i s) A ∧
      ∀ l≤2*(i+1), A l=(if l=2*(i+1) then Polynomial.C
        ((2*(n:ℂ)*(k:ℂ))^(2*(i+1))*(halfBeta k n)^(i+1)*universalRadialCoefficient i s) else 0) := by
  obtain ⟨A,hA,hu⟩ := m.actualRadial_unique_layers i hs
  refine ⟨A,⟨hA.1,hA.2,?_⟩,fun D hD => hu D ⟨hD.1,hD.2.1⟩⟩
  exact logLayers_leading hA.2 _ _ (m.exceptionalSheetRadial_log_leading i hs)

def separatedEndpoint (A : ℕ→ℕ→ℂ[X]) (N L : ℕ) (ell : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (N+1),logLayerSum (A i) L ell*(((Real.exp ell:ℂ)^2)⁻¹)^i

theorem separated_endpoint_mixed_error :
    ∃ A : ℕ→ℕ→ℂ[X],
      (∀ i, (∀ l,(A i l).natDegree≤l) ∧
        HasLogLayers (fun ell => m.actualSheetRadialEndpoint (logarithmicRayPoint g.hk n ell) i) (A i)) ∧
      ∀ N L : ℕ, ∃ E H : ℝ, 0≤E ∧ 0≤H ∧
        ∀ᶠ ell in atTop, ∀ hc : m.cutoff<logarithmicRayPoint g.hk n ell,
          let x := logarithmicRayPoint g.hk n ell
          ‖(m.ray hc).scaledRiccati (rayScale (scaledGenerator k g.hk.le n) x) x-
            separatedEndpoint A N L ell‖≤E*(1/(Real.exp ell)^2)^(N+1)+H*(logRate ell)^(L+1) := by
  obtain ⟨A,hA⟩ := m.absolute_endpoint_layers
  refine ⟨A,fun i => ⟨(hA i).1,(hA i).2.1⟩,fun N L => ?_⟩
  choose H hH hE using fun i => (hA i).2.2 L
  obtain ⟨T,C,hT,hC,E,hE',hRay⟩ := fixed_ray_radial_coefficients g.hk g.hn c (turnShift k n j)
  refine ⟨E N,∑ i ∈ Finset.range (N+1),H i,hE' N,Finset.sum_nonneg (fun i _ => hH i),?_⟩
  have hfin : ∀ᶠ ell in atTop, ∀ i ∈ Finset.range (N+1),
      ‖m.actualSheetRadialEndpoint (logarithmicRayPoint g.hk n ell) i-logLayerSum (A i) L ell‖≤H i*(logRate ell)^(L+1) := by
    exact (Finset.eventually_all _).mpr fun i _ => hE i
  filter_upwards [hfin,(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_ge_atTop T),
    eventually_ge_atTop (0:ℝ)] with ell he hT' hell
  intro hc
  dsimp only
  let x := logarithmicRayPoint g.hk n ell
  let ray := m.ray hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ray.radialProfileTruncation x N x) _).trans ?_
  have hR := (hRay x hT' ray (m.ray_R_lt hc) N x le_rfl).2
  refine add_le_add (hR.trans_eq (by rw [logarithmicRayPoint_distance])) ?_
  unfold RayData.radialProfileTruncation separatedEndpoint
  change ‖(∑ i ∈ Finset.range (N+1),ray.radialProfileCoefficient x i x*
      (((scaledGenerator k g.hk.le n).distance x:ℂ)^2)⁻¹^i)-
        ∑ i ∈ Finset.range (N+1),logLayerSum (A i) L ell*((Real.exp ell:ℂ)^2)⁻¹^i‖≤_
  have hd : (scaledGenerator k g.hk.le n).distance x=Real.exp ell := logarithmicRayPoint_distance g.hk n ell
  have hd' : (((scaledGenerator k g.hk.le n).distance x:ℂ)^2)⁻¹=((Real.exp ell:ℂ)^2)⁻¹ := by rw [hd]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hd']
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos ell).le]
  have hpow : ((Real.exp ell)^2)⁻¹^i≤1 := pow_le_one₀ (by positivity)
    ((inv_le_one₀ (by positivity : 0<(Real.exp ell)^2)).mpr (one_le_pow₀ (Real.one_le_exp_iff.mpr hell)))
  refine (mul_le_of_le_one_right (norm_nonneg _) hpow).trans ?_
  simpa only [actualSheetRadialEndpoint,dif_pos hc] using he i hi

end M15.Normalized.ComplexGeometry.MovingFamily
