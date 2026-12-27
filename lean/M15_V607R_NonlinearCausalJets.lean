import M15_V607R_ExponentialJet

/-! The actual quadratic Volterra radial recursion preserves weighted
logarithmic jets at every radial index. The coefficient arrays are
constructed by polynomial convolution and absolutely convergent causal
integration on a common infinite ray. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def causalRadial (K : ℝ→(ℝ×ℝ)→ℂ) (b : ℝ→ℝ→ℂ) :
    (i : ℕ)→ℝ→ℝ→ℂ
  | 0,ell,s => b ell s
  | j+1,ell,s => dampedCausalIntegral (fun z => K ell z*
      ∑ i : Fin (j+1),causalRadial K b i.val ell z.2*
        causalRadial K b (j-i.val) ell z.2) s
termination_by i _ _ => i
decreasing_by all_goals have := i.isLt; omega

def causalRadialJet (K : ℕ→(ℝ×ℝ)→ℂ[X]) (b : ℕ→ℝ→ℂ[X]) :
    (i : ℕ)→ℕ→ℝ→ℂ[X]
  | 0 => b
  | j+1 => integralLogJet (logJetProduct K
      (fun m z => ∑ i : Fin (j+1),logJetProduct
        (causalRadialJet K b i.val) (causalRadialJet K b (j-i.val)) m z.2))
termination_by i => i
decreasing_by all_goals have := i.isLt; omega

theorem causalRadial_meas {K : ℝ→(ℝ×ℝ)→ℂ} {b : ℝ→ℝ→ℂ}
    (hK : ∀ᶠ ell in atTop, StronglyMeasurable (K ell))
    (hb : ∀ᶠ ell in atTop, StronglyMeasurable (b ell)) (i : ℕ) :
    ∀ᶠ ell in atTop, StronglyMeasurable (causalRadial K b i ell) := by
  induction i using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      have he : causalRadial K b 0=b := by funext ell s; rw [causalRadial]
      rw [he]; exact hb
    | succ j =>
      have h1 : ∀ᶠ ell in atTop, ∀ i : Fin (j+1), StronglyMeasurable (causalRadial K b i.val ell) :=
        eventually_all.mpr fun i => ih i.val i.isLt
      have h2 : ∀ᶠ ell in atTop, ∀ i : Fin (j+1), StronglyMeasurable (causalRadial K b (j-i.val) ell) :=
        eventually_all.mpr fun i => ih _ (by omega)
      filter_upwards [hK,h1,h2] with ell hK h1 h2
      rw [show causalRadial K b (j+1) ell=fun s => dampedCausalIntegral (fun z => K ell z*
        ∑ i : Fin (j+1),causalRadial K b i.val ell z.2*causalRadial K b (j-i.val) ell z.2) s by
          funext s; rw [causalRadial]]
      exact dampedCausalIntegral_meas (hK.mul (Finset.stronglyMeasurable_sum _ fun i _ =>
        ((h1 i).measurable.comp measurable_snd).stronglyMeasurable.mul
        ((h2 i).measurable.comp measurable_snd).stronglyMeasurable))

theorem causalRadial_all_orders {K : ℝ→(ℝ×ℝ)→ℂ} {b : ℝ→ℝ→ℂ}
    {P : ℕ→(ℝ×ℝ)→ℂ[X]} {Q : ℕ→ℝ→ℂ[X]}
    (hK : HasWeightedLogJet causalDomain Prod.snd K P)
    (hP : JetAdmissible causalDomain Prod.snd P)
    (hb : HasWeightedLogJet (Ici (1:ℝ)) id b Q) (hQ : JetAdmissible (Ici (1:ℝ)) id Q)
    (hmK : ∀ᶠ ell in atTop, StronglyMeasurable (K ell))
    (hmb : ∀ᶠ ell in atTop, StronglyMeasurable (b ell)) (i : ℕ) :
    JetAdmissible (Ici (1:ℝ)) id (causalRadialJet P Q i) ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (causalRadial K b i) (causalRadialJet P Q i) := by
  induction i using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      have he : causalRadial K b 0=b := by funext ell s; rw [causalRadial]
      rw [he,causalRadialJet]; exact ⟨hQ,hb⟩
    | succ j =>
      let F := fun (i : Fin (j+1)) ell v => causalRadial K b i.val ell v*causalRadial K b (j-i.val) ell v
      let A := fun (i : Fin (j+1)) => logJetProduct (causalRadialJet P Q i.val) (causalRadialJet P Q (j-i.val))
      have hF (i : Fin (j+1)) : HasWeightedLogJet (Ici (1:ℝ)) id (F i) (A i) :=
        (ih i.val i.isLt).2.mul (fun _ hv => hv) (ih (j-i.val) (by omega)).2
      have hA (i : Fin (j+1)) : JetAdmissible (Ici (1:ℝ)) id (A i) :=
        (ih i.val i.isLt).1.mul (fun _ hv => hv) (ih (j-i.val) (by omega)).1
      have hS := HasWeightedLogJet.sum (D:=Ici (1:ℝ)) (w:=id) (fun _ hv => hv)
        Finset.univ F A (fun i _ => hF i)
      have hSA := JetAdmissible.sum (D:=Ici (1:ℝ)) (w:=id) (fun _ hv => hv)
        Finset.univ A (fun i _ => hA i)
      have hsnd (z : ℝ×ℝ) (hz : z∈causalDomain) : z.2∈Ici (1:ℝ) := causalWeight_ge z hz
      have hw (z : ℝ×ℝ) (hz : z∈causalDomain) : 0 ≤ z.2 ∧ z.2 ≤ z.2 :=
        ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩
      have hL := hS.pullback Prod.snd hsnd hw
      have hLA := hSA.pullback Prod.snd measurable_snd hsnd hw
      have hR := hK.mul causalWeight_ge hL
      have hRA := hP.mul causalWeight_ge hLA
      have h1 : ∀ᶠ ell in atTop, ∀ i : Fin (j+1), StronglyMeasurable (causalRadial K b i.val ell) :=
        eventually_all.mpr fun i => causalRadial_meas hmK hmb i.val
      have h2 : ∀ᶠ ell in atTop, ∀ i : Fin (j+1), StronglyMeasurable (causalRadial K b (j-i.val) ell) :=
        eventually_all.mpr fun i => causalRadial_meas hmK hmb (j-i.val)
      have hmeas : ∀ᶠ ell in atTop, StronglyMeasurable (fun z => K ell z*∑ i : Fin (j+1),F i ell z.2) := by
        filter_upwards [hmK,h1,h2] with ell hK h1 h2
        exact hK.mul (Finset.stronglyMeasurable_sum _ fun i _ =>
          ((h1 i).measurable.comp measurable_snd).stronglyMeasurable.mul
          ((h2 i).measurable.comp measurable_snd).stronglyMeasurable)
      have hV := hR.causalIntegration hRA hmeas
      have hVA := integralLogJet_admissible hRA
      have he : causalRadial K b (j+1)=fun ell s => dampedCausalIntegral (fun z => K ell z*∑ i : Fin (j+1),F i ell z.2) s := by
        funext ell s; rw [causalRadial]
      rw [he,causalRadialJet]
      exact ⟨hVA,hV⟩

theorem causalRadial_unique_layers {K : ℝ→(ℝ×ℝ)→ℂ} {b : ℝ→ℝ→ℂ}
    {P : ℕ→(ℝ×ℝ)→ℂ[X]} {Q : ℕ→ℝ→ℂ[X]}
    (hK : HasWeightedLogJet causalDomain Prod.snd K P)
    (hP : JetAdmissible causalDomain Prod.snd P)
    (hb : HasWeightedLogJet (Ici (1:ℝ)) id b Q) (hQ : JetAdmissible (Ici (1:ℝ)) id Q)
    (hmK : ∀ᶠ ell in atTop, StronglyMeasurable (K ell))
    (hmb : ∀ᶠ ell in atTop, StronglyMeasurable (b ell)) (i : ℕ) {s : ℝ} (hs : 1≤s) :
    ∃! A : ℕ→ℂ[X], (∀ m, (A m).natDegree≤m) ∧ HasLogLayers (fun ell => causalRadial K b i ell s) A := by
  obtain ⟨hA,hJ⟩ := causalRadial_all_orders hK hP hb hQ hmK hmb i
  exact ⟨fun m => causalRadialJet P Q i m s,⟨fun m => hA.1 m s,hJ.scalar_layers hs⟩,
    fun A hA' => logLayers_unique hA'.2 (hJ.scalar_layers hs)⟩

end M15.Normalized.ComplexGeometry
