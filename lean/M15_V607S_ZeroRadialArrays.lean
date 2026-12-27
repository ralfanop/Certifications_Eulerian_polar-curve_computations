import M15_V607S_BoundedLogProfiles
import M15_V607S_ZeroLogEquation

/-! A single absolute radial array for the actual zero-energy global central
basis. Each entry has its own complete, uniquely identifiable inverse and
iterated logarithmic array. No frequency or accuracy parameter occurs in
the definition. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE BoundedLogProfile
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def centralPotentialProfile : BoundedLogProfile where
  value := g.centralLogPotential c
  array := Classical.choose (g.centralLogPotential_jet c)
  measurable := fun ell => (g.centralLogPotential_cont c ell).stronglyMeasurable
  bounded := by
    obtain ⟨M,hM,h⟩ := g.centralLogPotential_bound c
    exact ⟨M,hM,fun ell s _ => h ell s⟩
  admissible := (Classical.choose_spec (g.centralLogPotential_jet c)).1
  jet := (Classical.choose_spec (g.centralLogPotential_jet c)).2

def centralRadialProfile (v : State) : ℕ→BoundedLogProfile×BoundedLogProfile
  | 0 => (constant (g.asymptoticData c v).1,constant (g.asymptoticData c v).2)
  | 1 => (radialStep (g.centralPotentialProfile c) (constant (g.asymptoticData c v).2) 1 (by decide),constant 0)
  | 2 => ((radialStep (g.centralPotentialProfile c) (constant (g.asymptoticData c v).1) 2 (by decide)).add
      (radialStep (g.centralPotentialProfile c) (centralRadialProfile v 1).2 2 (by decide)),
      (radialStep (g.centralPotentialProfile c) (constant (g.asymptoticData c v).2) 2 (by decide)).neg)
  | m+3 => ((radialStep (g.centralPotentialProfile c) (centralRadialProfile v (m+1)).1 (m+3) (by omega)).add
      (radialStep (g.centralPotentialProfile c) (centralRadialProfile v (m+2)).2 (m+3) (by omega)),
      ((radialStep (g.centralPotentialProfile c) (centralRadialProfile v m).1 (m+3) (by omega)).add
        (radialStep (g.centralPotentialProfile c) (centralRadialProfile v (m+1)).2 (m+3) (by omega))).neg)

def centralRadialValue (v : State) (m : ℕ) (ell s : ℝ) : State :=
  ((g.centralRadialProfile c v m).1.value ell s,(g.centralRadialProfile c v m).2.value ell s)

def centralAbsoluteArray (v : State) (m a : ℕ) : Polynomial ℂ × Polynomial ℂ :=
  ((g.centralRadialProfile c v m).1.array a 1,(g.centralRadialProfile c v m).2.array a 1)

theorem centralAbsoluteArray_degree (v : State) (m a : ℕ) :
    ((g.centralAbsoluteArray c v m a).1).natDegree≤a ∧
      ((g.centralAbsoluteArray c v m a).2).natDegree≤a :=
  ⟨(g.centralRadialProfile c v m).1.admissible.1 a 1,
    (g.centralRadialProfile c v m).2.admissible.1 a 1⟩

theorem centralAbsoluteArray_layers (v : State) (m : ℕ) :
    HasLogLayers (fun ell => (g.centralRadialValue c v m ell 1).1)
      (fun a => (g.centralAbsoluteArray c v m a).1) ∧
    HasLogLayers (fun ell => (g.centralRadialValue c v m ell 1).2)
      (fun a => (g.centralAbsoluteArray c v m a).2) := by
  unfold centralRadialValue centralAbsoluteArray
  exact ⟨(g.centralRadialProfile c v m).1.absolute_layers (by norm_num : 1≤(1:ℝ)),
    (g.centralRadialProfile c v m).2.absolute_layers (by norm_num : 1≤(1:ℝ))⟩

theorem centralAbsoluteArray_unique (v : State) (m : ℕ) {Q : ℕ→Polynomial ℂ × Polynomial ℂ}
    (h₁ : HasLogLayers (fun ell => (g.centralRadialValue c v m ell 1).1) (fun a => (Q a).1))
    (h₂ : HasLogLayers (fun ell => (g.centralRadialValue c v m ell 1).2) (fun a => (Q a).2)) :
    Q=g.centralAbsoluteArray c v m := by
  have h := g.centralAbsoluteArray_layers c v m
  have H₁ := logLayers_unique h₁ h.1
  have H₂ := logLayers_unique h₂ h.2
  funext a
  exact Prod.ext (congrFun H₁ a) (congrFun H₂ a)

theorem centralRadialValue_meas (v : State) (m : ℕ) (ell : ℝ) :
    StronglyMeasurable (g.centralRadialValue c v m ell) :=
  (g.centralRadialProfile c v m).1.measurable ell |>.prodMk ((g.centralRadialProfile c v m).2.measurable ell)

theorem centralRadialValue_bound (v : State) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ell s, 1≤s → ‖g.centralRadialValue c v m ell s‖≤C := by
  obtain ⟨A,hA,h₁⟩ := (g.centralRadialProfile c v m).1.bounded
  obtain ⟨B,hB,h₂⟩ := (g.centralRadialProfile c v m).2.bounded
  exact ⟨max A B,hA.trans (le_max_left _ _),fun ell s hs =>
    max_le_max (h₁ ell s hs) (h₂ ell s hs)⟩

theorem centralRadialValue_zero (v : State) (ell s : ℝ) :
    g.centralRadialValue c v 0 ell s=g.asymptoticData c v := by
  simp [centralRadialValue,centralRadialProfile,BoundedLogProfile.constant]

/-- Each radial sector is driven solely by strictly lower radial sectors. -/
theorem centralRadialValue_step (v : State) (m : ℕ) (hm : 0<m) (ell s : ℝ) :
    let F := g.centralLogPotential c ell
    let z := fun i u => g.centralRadialValue c v i ell u
    let L := fun p (component : State→ℂ) =>
      if p≤m then backwardLaplace m (fun u => F u*component (z (m-p) u)) s else 0
    z m s=(L 2 Prod.fst+L 1 Prod.snd,-(L 3 Prod.fst+L 2 Prod.snd)) := by
  obtain _|m := m
  · omega
  obtain _|m := m
  · simp [centralRadialValue,centralRadialProfile,BoundedLogProfile.constant,
      BoundedLogProfile.radialStep,BoundedLogProfile.laplace,BoundedLogProfile.mul,centralPotentialProfile]
  obtain _|m := m
  · simp [centralRadialValue,centralRadialProfile,BoundedLogProfile.constant,
      BoundedLogProfile.radialStep,BoundedLogProfile.laplace,BoundedLogProfile.mul,
      BoundedLogProfile.neg,BoundedLogProfile.add,centralPotentialProfile]
  · have h₁ : 1≤m+3 := by omega
    have h₂ : 2≤m+3 := by omega
    have h₃ : 3≤m+3 := by omega
    simp only [centralRadialValue,centralRadialProfile,BoundedLogProfile.radialStep,
      BoundedLogProfile.laplace,BoundedLogProfile.mul,BoundedLogProfile.neg,BoundedLogProfile.add,
      centralPotentialProfile,h₁,h₂,h₃,if_pos,show m+1+1+1-2=m+1 by omega,
      show m+1+1+1-1=m+2 by omega,show m+1+1+1-3=m by omega]

end M15.Normalized.ComplexGeometry.LogGeometry
