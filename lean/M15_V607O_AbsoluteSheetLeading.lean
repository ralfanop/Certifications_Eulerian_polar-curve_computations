import M15_V607O_SheetSourceLimit

/-! Extraction of the genuine leading coefficient of every nonlinear
radial sector on every fixed deck sheet. The exceptional coupling
requires an additional inverse-square normalization of the source. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

def sheetRadialOf {k : ℝ} (hk : 0<k) (n : ℕ) (y x : ℝ) (p : ℝ→ℂ) (i : ℕ) (s : ℝ) : ℂ :=
  radialCoefficient (volume.restrict (Ioi (1:ℝ))) (sheetScaledKernel hk n y x)
    (sheetScaledWeight hk n y x) (sheetSourceOf hk n y x p) i s

theorem sheetRadialOf_homogeneous {k : ℝ} (hk : 0<k) (n : ℕ) (y x : ℝ)
    (p : ℝ→ℂ) (a : ℂ) (i : ℕ) (s : ℝ) :
    sheetRadialOf hk n y x (fun v => a*p v) i s=a^(i+1)*sheetRadialOf hk n y x p i s := by
  have he : sheetSourceOf hk n y x (fun v => a*p v)=fun s => a*sheetSourceOf hk n y x p s := by
    funext s
    unfold sheetSourceOf applyKernel
    rw [mul_left_comm a]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    ring
  unfold sheetRadialOf
  rw [he,radialCoefficient_homogeneous]

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)
include m

theorem sheetRadialOf_limit (p : ℝ→ℝ→ℂ) (a : ℂ) {C : ℝ} (hC : 0≤C)
    (hreg : ∀ᶠ x : ℝ in atTop, StronglyMeasurable (p x) ∧ ∀ v≥1, ‖p x v‖≤C)
    (hp : ∀ v≥1, Tendsto (fun x => p x v) atTop (𝓝 a))
    (i : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun x => sheetRadialOf g.hk n (turnShift k n j) x (p x) i s) atTop
      (𝓝 (a^(i+1)*universalRadialCoefficient i s)) := by
  let y := turnShift k n j
  let K := sheetScaledKernel g.hk n y
  let w := sheetScaledWeight g.hk n y
  let b := fun x => sheetSourceOf g.hk n y x (p x)
  let μ := volume.restrict (Ioi (1:ℝ))
  let D := fun v => 2*‖fixedWeight v‖
  obtain ⟨T,hT,hJ⟩ := fixed_ray_J_upper g.hk g.hn y
  have hD : IntegrableOn D (Ioi (1:ℝ)) := fixedWeight_mass.1.norm.const_mul 2
  have hwreg : ∀ᶠ x : ℝ in atTop, ∀ v≥1, ‖w x v‖≤D v := by
    filter_upwards [eventually_ge_atTop T] with x hx v hv
    let t := sheetScaledPoint g.generator x v
    have ht : T≤t := hx.trans (sheetScaledPoint_ge _ (hT.trans_le hx).le v)
    have h := hJ t ht
    unfold w D sheetScaledWeight sheetScaledJacobian
    dsimp only
    change ‖fixedWeight v * (Jplus k n (shifted y t)/(g.generator.D t:ℂ))‖≤2*‖fixedWeight v‖
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (g.generator.D_pos t).le]
    have h' : ‖Jplus k n (shifted y t)‖/g.generator.D t≤2 :=
      (div_le_iff₀ (g.generator.D_pos _)).mpr h
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hphase : ∀ᶠ x : ℝ in atTop,
      StronglyMeasurable (fun z : ℝ×ℝ => sheetScaledPhase g.hk n y x z.1 z.2) ∧
      ∀ s v, ‖sheetScaledPhase g.hk n y x s v‖≤1 := by
    filter_upwards [eventually_gt_atTop m.cutoff] with x hx
    exact (m.ray hx).sheetScaledPhase_regular (m.pos_of_cutoff hx) (m.ray_R_lt hx).le
  have hb : ∀ v≥1, Tendsto (fun x => b x v) atTop (𝓝 (fixedSource (fun _ => a) v)) := by
    intro v hv
    apply sheetSourceOf_limit g.hn (phase_turnShift g.hk g.hn j) p a hC _ hp hv
    filter_upwards [hphase,hreg] with x hx hr
    exact ⟨hx.1,hx.2,hr.1,hr.2⟩
  have hreg' : ∀ᶠ x : ℝ in atTop,
      StronglyMeasurable (fun p : ℝ×ℝ => K x p.1 p.2) ∧
      (∀ s v, ‖K x s v‖≤1) ∧ StronglyMeasurable (w x) ∧
      IntegrableOn (w x) (Ioi (1:ℝ)) ∧ (∫ v in Ioi (1:ℝ), ‖w x v‖)≤1 ∧
      (∀ v≥1, ‖w x v‖≤D v) ∧ StronglyMeasurable (b x) ∧ (∀ s≥1, ‖b x s‖≤C/3) := by
    filter_upwards [hreg,hwreg,eventually_gt_atTop m.cutoff] with x hx hw hcut
    let d := m.ray hcut
    have hx0 := m.pos_of_cutoff hcut
    have hd := (m.ray_R_lt hcut).le
    obtain ⟨hK,hKn⟩ := d.sheetScaledKernel_regular (hk:=g.hk) hx0 hd
    have hwm := (d.sheetScaledProfiles_meas (hk:=g.hk) hx0 hd).1
    have hdom : ∀ᵐ v ∂μ, ‖w x v‖≤D v :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun v hv => hw v (show 1<v from hv).le)
    have hwi : IntegrableOn (w x) (Ioi (1:ℝ)) := hD.mono' hwm.aestronglyMeasurable hdom
    have hmass : (∫ v in Ioi (1:ℝ),‖w x v‖)≤1 := by
      refine (integral_mono_ae hwi.norm hD hdom).trans_eq ?_
      unfold D
      rw [integral_const_mul,fixedWeight_mass.2]
      norm_num
    exact ⟨hK,hKn,hwm,hwi,hmass,hw,sheetSourceOf_meas (hk:=g.hk) d hx0 hd hx.1,
      fun s hs => sheetSourceOf_bound (hk:=g.hk) d hx0 hd hx.1 hC hx.2 hs⟩
  have h := radialCoefficient_family_limit K w b fixedKernel fixedWeight (fixedSource (fun _ => a)) D
    1 (C/3) zero_le_one (by positivity) hD hreg'
    (fun s hs v hv => sheetScaledKernel_limit g.hk g.hn (phase_turnShift g.hk g.hn j) hs hv)
    (fun v _ => sheetScaledWeight_limit g.hk g.hn (phase_turnShift g.hk g.hn j) v) hb i s hs
  change Tendsto (fun x => sheetRadialOf g.hk n y x (p x) i s) atTop
    (𝓝 (fixedRadialCoefficient (fun _ => a) i s)) at h
  have he : fixedRadialCoefficient (fun _ => a) i s =
      a^(i+1)*universalRadialCoefficient i s := by
    simpa only [mul_one,universalRadialCoefficient] using fixedRadialCoefficient_scale (fun _ => 1) a i s
  rwa [he] at h

theorem absoluteSheetRadial_leading (i : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun x => sheetRadialCoefficient g.hk n c (turnShift k n j) x i s) atTop
      (𝓝 ((inverseFourth k n c)^(i+1)*universalRadialCoefficient i s)) := by
  let y := turnShift k n j
  let C := ‖inverseFourth k n c‖+1
  have h := (ray_weight_limit g.hk g.hn c (phase_turnShift g.hk g.hn j)).norm.eventually_lt_const
    (show ‖inverseFourth k n c‖<C by unfold C; linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hreg : ∀ᶠ x : ℝ in atTop, StronglyMeasurable (sheetScaledPotential g.hk n c y x) ∧
      ∀ v≥1, ‖sheetScaledPotential g.hk n c y x v‖≤C := by
    filter_upwards [eventually_ge_atTop T,eventually_gt_atTop m.cutoff] with x hx hc
    refine ⟨((m.ray hc).sheetScaledProfiles_meas (m.pos_of_cutoff hc) (m.ray_R_lt hc).le).2,?_⟩
    intro v hv
    let t := sheetScaledPoint g.generator x v
    have ht := hx.trans (sheetScaledPoint_ge g.generator (m.pos_of_cutoff hc).le v)
    have hb := (hT t ht).le
    convert hb using 2
    change (g.generator.distance t:ℂ)^4*(P k n c (shifted y t)*
      (Jplus k n (shifted y t)/(g.generator.D t:ℂ)))=
      (g.generator.distance t:ℂ)^4*(P k n c (shifted y t)*Jplus k n (shifted y t))/(g.generator.D t:ℂ)
    ring
  exact m.sheetRadialOf_limit (sheetScaledPotential g.hk n c y) _ (by unfold C; positivity)
    hreg (fun v _ => sheetScaledPotential_limit g.hk g.hn c (phase_turnShift g.hk g.hn j) v) i hs

end MovingFamily
end M15.Normalized.ComplexGeometry

namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

theorem sheetScaledExceptionalPotential_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) {v : ℝ} (hv : 1≤v) :
    Tendsto (fun x : ℝ => (x:ℂ)^2*sheetScaledPotential hk n (1/2) y x v) atTop (𝓝 (halfBeta k n)) := by
  let g := scaledGenerator k hk.le n
  have hr := rayScaledPoint_ratio_limit hk hn hv
  have h := (half_ray_weight_limit hk hn hy).comp (sheetScaledPoint_atTop g v)
  have hh := (hr.pow 2).mul h
  simp only [one_pow,one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  let t := sheetScaledPoint g x v
  have ht : 0<t := hx.trans_le (sheetScaledPoint_ge g hx.le v)
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  change ((x:ℂ)/(rayScaledPoint g x v:ℂ))^2*((t:ℂ)^2*
    ((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)))=_
  have he : rayScaledPoint g x v=t := by unfold t sheetScaledPoint; rw [fixedScale_eq hv]
  rw [he,div_pow]
  change ((x:ℂ)^2/(t:ℂ)^2)*((t:ℂ)^2*((g.distance t:ℂ)^4*
    (P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/(g.D t:ℂ)))=
      (x:ℂ)^2*((g.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*
        (Jplus k n (shifted y t)/(g.D t:ℂ))))
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ht')]
  ring

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {j : ℤ}
variable (m : MovingFamily g (1/2) j)
include m

theorem exceptionalSheetRadial_leading (i : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun x : ℝ => (x:ℂ)^(2*(i+1))*sheetRadialCoefficient g.hk n (1/2)
      (turnShift k n j) x i s) atTop
      (𝓝 ((halfBeta k n)^(i+1)*universalRadialCoefficient i s)) := by
  let y := turnShift k n j
  let C := ‖halfBeta k n‖+1
  let p := fun (x v : ℝ) => (x:ℂ)^2*sheetScaledPotential g.hk n (1/2) y x v
  have h := (half_ray_weight_limit g.hk g.hn (phase_turnShift g.hk g.hn j)).norm.eventually_lt_const
    (show ‖halfBeta k n‖<C by unfold C; linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hreg : ∀ᶠ x : ℝ in atTop, StronglyMeasurable (p x) ∧ ∀ v≥1, ‖p x v‖≤C := by
    filter_upwards [eventually_ge_atTop T,eventually_gt_atTop m.cutoff] with x hx hc
    refine ⟨stronglyMeasurable_const.mul ((m.ray hc).sheetScaledProfiles_meas
      (m.pos_of_cutoff hc) (m.ray_R_lt hc).le).2,?_⟩
    intro v hv
    let t := sheetScaledPoint g.generator x v
    have hxt := sheetScaledPoint_ge g.generator (m.pos_of_cutoff hc).le v
    have ht := hx.trans hxt
    have hb := (hT t ht).le
    have he : ‖(t:ℂ)^2*sheetScaledPotential g.hk n (1/2) y x v‖≤C := by
      convert hb using 2
      change (t:ℂ)^2*((g.generator.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*
        (Jplus k n (shifted y t)/(g.generator.D t:ℂ))))=
        (t:ℂ)^2*((g.generator.distance t:ℂ)^4*(P k n (1/2) (shifted y t)*Jplus k n (shifted y t))/
          (g.generator.D t:ℂ))
      ring
    unfold p
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (m.pos_of_cutoff hc).le]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ((m.pos_of_cutoff hc).trans_le hxt).le] at he
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m.pos_of_cutoff hc).le hxt _) (norm_nonneg _)).trans he
  have H := m.sheetRadialOf_limit p _ (show 0≤C by unfold C; positivity) hreg
    (fun v hv => sheetScaledExceptionalPotential_limit g.hk g.hn (phase_turnShift g.hk g.hn j) hv) i hs
  apply H.congr
  intro x
  unfold p
  rw [sheetRadialOf_homogeneous,← pow_mul]
  rfl

/-- The leading coefficient in the actual logarithmic threshold scale,
not just in the unphysical generator variable. -/
theorem exceptionalSheetRadial_log_leading (i : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun ell : ℝ => (ell:ℂ)^(2*(i+1))*sheetRadialCoefficient g.hk n (1/2)
      (turnShift k n j) (g.generator.U (Real.exp ell)) i s) atTop
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^(2*(i+1))*(halfBeta k n)^(i+1)*universalRadialCoefficient i s)) := by
  have ht := m.exceptionalSheetRadial_leading i hs
  have hlog := Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator g.hk g.hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hlog
  have hU : Tendsto (fun ell : ℝ => g.generator.U (Real.exp ell)) atTop atTop :=
    g.generator.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  have hlim := ((hlog.pow (2*(i+1))).mul ht).comp hU
  simp only [mul_assoc] at hlim ⊢
  apply hlim.congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with ell he
  let x := g.generator.U (Real.exp ell)
  have hx : (x:ℂ)≠0 := by exact_mod_cast (show 0<x from he).ne'
  change ((Real.log (g.generator.distance x):ℂ)/(x:ℂ))^(2*(i+1))*
      ((x:ℂ)^(2*(i+1))*sheetRadialCoefficient g.hk n (1/2) (turnShift k n j) x i s)=_
  rw [g.generator.distance_U,Real.log_exp,div_pow,div_mul_eq_mul_div]
  field_simp [hx] <;> ring

end MovingFamily
end M15.Normalized.ComplexGeometry

namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def actualSheetRadialEndpoint (x : ℝ) (i : ℕ) : ℂ :=
  if h : m.cutoff<x then (m.ray h).radialProfileCoefficient x i x else 0

theorem actualSheetRadialEndpoint_leading (i : ℕ) :
    Tendsto (fun x => m.actualSheetRadialEndpoint x i) atTop
      (𝓝 ((inverseFourth k n c)^(i+1)*universalRadialCoefficient i 1)) := by
  apply (m.absoluteSheetRadial_leading i le_rfl).congr'
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  rw [actualSheetRadialEndpoint,dif_pos hx,
    (m.ray hx).sheetRescaledRadial_center (hk:=g.hk) (m.pos_of_cutoff hx) (m.ray_R_lt hx).le]

theorem actualSheetRadialEndpoint_exceptional {g : LogGeometry k n B} (m : MovingFamily g (1/2) j)
    (i : ℕ) :
    Tendsto (fun x : ℝ => (x:ℂ)^(2*(i+1))*m.actualSheetRadialEndpoint x i) atTop
      (𝓝 ((halfBeta k n)^(i+1)*universalRadialCoefficient i 1)) := by
  apply (m.exceptionalSheetRadial_leading i le_rfl).congr'
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  rw [actualSheetRadialEndpoint,dif_pos hx,
    (m.ray hx).sheetRescaledRadial_center (hk:=g.hk) (m.pos_of_cutoff hx) (m.ray_R_lt hx).le]

end M15.Normalized.ComplexGeometry.MovingFamily
