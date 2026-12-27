import M15_V607S_ZeroRadialArrays
import M15_V607S_RadialSumTransport

/-! The finite radial truncations of the central array solve an exact
triangular truncated backward equation, with no approximate coefficient
identifications. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def centralRadialTrunc (v : State) (N : ℕ) (ell s : ℝ) : State :=
  (scalarRadialSum ell (fun m u => (g.centralRadialValue c v m ell u).1) N s,
    scalarRadialSum ell (fun m u => (g.centralRadialValue c v m ell u).2) N s)

theorem centralRadialTrunc_zero (v : State) (ell s : ℝ) :
    g.centralRadialTrunc c v 0 ell s=0 := by simp [centralRadialTrunc,scalarRadialSum]

theorem centralRadialTrunc_meas (v : State) (N : ℕ) (ell : ℝ) :
    StronglyMeasurable (g.centralRadialTrunc c v N ell) :=
  (scalarRadialSum_meas ell _ N (fun m => (g.centralRadialProfile c v m).1.measurable ell)).prodMk
    (scalarRadialSum_meas ell _ N (fun m => (g.centralRadialProfile c v m).2.measurable ell))

theorem centralRadialTrunc_fst_meas (v : State) (N : ℕ) (ell : ℝ) :
    StronglyMeasurable (fun u => (g.centralRadialTrunc c v N ell u).1) :=
  scalarRadialSum_meas ell _ N (fun m => (g.centralRadialProfile c v m).1.measurable ell)

theorem centralRadialTrunc_snd_meas (v : State) (N : ℕ) (ell : ℝ) :
    StronglyMeasurable (fun u => (g.centralRadialTrunc c v N ell u).2) :=
  scalarRadialSum_meas ell _ N (fun m => (g.centralRadialProfile c v m).2.measurable ell)

theorem centralRadialTrunc_bound (v : State) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ell≥0, ∀ s≥1, ‖g.centralRadialTrunc c v N ell s‖≤C := by
  choose C hC hb using g.centralRadialValue_bound c v
  refine ⟨∑ m ∈ Finset.range N,C m,Finset.sum_nonneg (fun m _ => hC m),fun ell he s hs => ?_⟩
  change max ‖∑ m ∈ Finset.range N,logRadialPower ell s m*(g.centralRadialValue c v m ell s).1‖
    ‖∑ m ∈ Finset.range N,logRadialPower ell s m*(g.centralRadialValue c v m ell s).2‖≤_
  have H (P : State→ℂ) (hP : ∀ z, ‖P z‖≤‖z‖) :
      ‖∑ m ∈ Finset.range N,logRadialPower ell s m*P (g.centralRadialValue c v m ell s)‖≤
        ∑ m ∈ Finset.range N,C m :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => by
      rw [norm_mul]
      exact (mul_le_mul (logRadialPower_norm_le_one he hs m) ((hP _).trans (hb m ell s hs))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  exact max_le (H Prod.fst norm_fst_le) (H Prod.snd norm_snd_le)

theorem centralRadialTrunc_shift (v : State) {ell : ℝ} (he : 0≤ell) {s : ℝ} (hs : 1≤s)
    {p : ℕ} (hp : 0<p) (N : ℕ) (P : State→ℂ)
    (hm : ∀ m, StronglyMeasurable (fun u => P (g.centralRadialValue c v m ell u)))
    (hP : ∀ z, ‖P z‖≤‖z‖) :
    (∑ i ∈ Finset.range N, if p ≤ i then logRadialPower ell s i*
      backwardLaplace i (fun u => g.centralLogPotential c ell u*P (g.centralRadialValue c v (i-p) ell u)) s else 0)=
      logRadialPower ell s p*backwardLaplace p (fun u => g.centralLogPotential c ell u*
        scalarRadialSum ell (fun m u => P (g.centralRadialValue c v m ell u)) (N-p) u) s := by
  obtain ⟨M,hM,hF⟩ := g.centralLogPotential_bound c
  let Z := fun m u => P (g.centralRadialValue c v m ell u)
  let F := g.centralLogPotential c ell
  let f := fun m : ℕ => logRadialPower ell s (p+m)*backwardLaplace (p+m:ℕ) (fun u => F u*Z m u) s
  have H : ∀ i : ℕ, (if p ≤ i then logRadialPower ell s i*
      backwardLaplace i (fun u => F u*Z (i-p) u) s else 0)=(if p ≤ i then f (i-p) else 0) := by
    intro i
    by_cases hi : p ≤ i
    · simp only [hi,if_pos,f,show p+(i-p)=i by omega]
    · simp [hi]
  change (∑ i ∈ Finset.range N, (if p ≤ i then logRadialPower ell s i*
      backwardLaplace i (fun u => F u*Z (i-p) u) s else 0))= _
  simp_rw [H]
  rw [sum_cond_shift]
  have hb (m : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ u≥1, ‖Z m u‖≤C := by
    obtain ⟨C,hC,h⟩ := g.centralRadialValue_bound c v m
    exact ⟨C,hC,fun u hu => (hP _).trans (h ell u hu)⟩
  exact (scalarRadialSum_transfer he hM (g.centralLogPotential_cont c ell).stronglyMeasurable
    (fun u _ => hF ell u) hm hb hp (N-p) hs).symm

theorem centralRadialTrunc_equation (v : State) {N : ℕ} (hN : 0<N) {ell : ℝ}
    (he : 0≤ell) {s : ℝ} (hs : 1≤s) :
    let P := g.asymptoticData c v
    let F := g.centralLogPotential c ell
    let Z := fun m u => g.centralRadialTrunc c v m ell u
    Z N s=(P.1+logRadialPower ell s 2*backwardLaplace 2 (fun u => F u*(Z (N-2) u).1) s+
      logRadialPower ell s 1*backwardLaplace 1 (fun u => F u*(Z (N-1) u).2) s,
      P.2-logRadialPower ell s 3*backwardLaplace 3 (fun u => F u*(Z (N-3) u).1) s-
      logRadialPower ell s 2*backwardLaplace 2 (fun u => F u*(Z (N-2) u).2) s) := by
  dsimp only
  let P := g.asymptoticData c v
  let F := g.centralLogPotential c ell
  let Z := fun m u => g.centralRadialValue c v m ell u
  let U := fun p : ℕ => fun i : ℕ => fun π : State→ℂ =>
    if p ≤ i then logRadialPower ell s i*backwardLaplace i (fun u => F u*π (Z (i-p) u)) s else 0
  have H₁ (i : ℕ) : logRadialPower ell s i*(Z i s).1=(if i=0 then P.1 else 0)+U 2 i Prod.fst+U 1 i Prod.snd := by
    cases i with
    | zero => simp [Z,g.centralRadialValue_zero,logRadialPower,U,P]
    | succ i =>
      have h := congrArg Prod.fst (g.centralRadialValue_step c v (i+1) (by omega) ell s)
      dsimp only at h
      simp only [Z,h,Nat.succ_ne_zero,if_false,zero_add,U,F]
      by_cases h2 : 2 ≤ i+1 <;> simp [h2,show 1 ≤ i+1 by omega] <;> ring
  have H₂ (i : ℕ) : logRadialPower ell s i*(Z i s).2=(if i=0 then P.2 else 0)-U 3 i Prod.fst-U 2 i Prod.snd := by
    cases i with
    | zero => simp [Z,g.centralRadialValue_zero,logRadialPower,U,P]
    | succ i =>
      have h := congrArg Prod.snd (g.centralRadialValue_step c v (i+1) (by omega) ell s)
      dsimp only at h
      simp only [Z,h,Nat.succ_ne_zero,if_false,U,F]
      by_cases h3 : 3 ≤ i+1 <;> by_cases h2 : 2 ≤ i+1 <;> simp [h3,h2] <;> ring
  have hs₀ (a : ℂ) : (∑ i ∈ Finset.range N,if i=0 then a else 0)=a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b hb hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_range.mpr hN)).elim
  have h21 := g.centralRadialTrunc_shift c v he hs (p:=2) (by decide) N Prod.fst
    (fun m => (g.centralRadialProfile c v m).1.measurable ell) norm_fst_le
  have h12 := g.centralRadialTrunc_shift c v he hs (p:=1) (by decide) N Prod.snd
    (fun m => (g.centralRadialProfile c v m).2.measurable ell) norm_snd_le
  have h31 := g.centralRadialTrunc_shift c v he hs (p:=3) (by decide) N Prod.fst
    (fun m => (g.centralRadialProfile c v m).1.measurable ell) norm_fst_le
  have h22 := g.centralRadialTrunc_shift c v he hs (p:=2) (by decide) N Prod.snd
    (fun m => (g.centralRadialProfile c v m).2.measurable ell) norm_snd_le
  apply Prod.ext
  · change (∑ i ∈ Finset.range N,logRadialPower ell s i*(Z i s).1)=_
    simp_rw [H₁,Finset.sum_add_distrib,hs₀]
    change P.1+(∑ i ∈ Finset.range N,U 2 i Prod.fst)+(∑ i ∈ Finset.range N,U 1 i Prod.snd)=_
    rw [show (∑ i ∈ Finset.range N,U 2 i Prod.fst)=_ from h21,
      show (∑ i ∈ Finset.range N,U 1 i Prod.snd)=_ from h12]
    push_cast <;> rfl
  · change (∑ i ∈ Finset.range N,logRadialPower ell s i*(Z i s).2)=_
    simp_rw [H₂,Finset.sum_sub_distrib,hs₀]
    change P.2-(∑ i ∈ Finset.range N,U 3 i Prod.fst)-(∑ i ∈ Finset.range N,U 2 i Prod.snd)=_
    rw [show (∑ i ∈ Finset.range N,U 3 i Prod.fst)=_ from h31,
      show (∑ i ∈ Finset.range N,U 2 i Prod.snd)=_ from h22]
    push_cast <;> rfl

end M15.Normalized.ComplexGeometry.LogGeometry
