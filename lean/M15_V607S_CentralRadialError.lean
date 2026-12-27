import M15_V607S_CentralRadialTrunc

/-! All radial orders of the actual zero-energy global central basis;
each fixed radial sector is already supplied with its absolute logarithmic
coefficient array in ZeroRadialArrays. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem backward_radial_difference {ell : ℝ} (he : 0≤ell) {s : ℝ} (hs : 1≤s)
    {p : ℕ} (hp : 0<p) (N : ℕ) {F f h : ℝ→ℂ}
    (hF : StronglyMeasurable F) (hf : StronglyMeasurable f) (hh : StronglyMeasurable h)
    {M A B C : ℝ} (hM : 0≤M) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hFb : ∀ u≥1, ‖F u‖≤M) (hfb : ∀ u≥1, ‖f u‖≤A) (hhb : ∀ u≥1, ‖h u‖≤B)
    (herr : ∀ u≥1, ‖f u-h u‖≤C*(Real.exp (-ell))^(N-p)) :
    ‖logRadialPower ell s p*(backwardLaplace p (fun u => F u*f u) s-
      backwardLaplace p (fun u => F u*h u) s)‖≤
      (2*M*C*causalMomentConstant 0)*(Real.exp (-ell))^N := by
  let r := Real.exp (-ell)
  have hr : 0<r := Real.exp_pos _
  have hr1 : r≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)
  have hb₁ : ∀ u≥1, ‖F u*f u‖≤M*A := fun u hu => by
    rw [norm_mul]
    exact mul_le_mul (hFb u hu) (hfb u hu) (norm_nonneg _) hM
  have hb₂ : ∀ u≥1, ‖F u*h u‖≤M*B := fun u hu => by
    rw [norm_mul]
    exact mul_le_mul (hFb u hu) (hhb u hu) (norm_nonneg _) hM
  have hb₃ : ∀ u≥1, ‖F u*(f u-h u)‖≤M*C*r^(N-p) := fun u hu => by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hFb u hu) (herr u hu) (norm_nonneg _) hM
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hp
  rw [backwardLaplace_sub (f:=fun u => F u*f u) (h:=fun u => F u*h u) hp' (hF.mul hf) (hF.mul hh) (mul_nonneg hM hA) (mul_nonneg hM hB) hb₁ hb₂ hs]
  simp_rw [← mul_sub]
  have H := (backwardLaplace_integrable_bound hp' (show 0≤M*C*r^(N-p) by positivity)
    (hF.mul (hf.sub hh)) hb₃ hs).2
  rw [norm_mul]
  refine (mul_le_mul (logRadialPower_bound hs p) H (norm_nonneg _) (by positivity)).trans ?_
  change r^p*(2*(M*C*r^(N-p))*causalMomentConstant 0)≤_
  have hc := causalMomentConstant_nonneg 0
  calc
    _ = (2*M*C*causalMomentConstant 0)*r^(p+(N-p)) := by rw [pow_add]; ring
    _ ≤ (2*M*C*causalMomentConstant 0)*r^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity)

end M15.Normalized.ComplexGeometry
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem centralRadial_all_orders (v : State) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ell≥0, ∀ s≥1,
      ‖g.centralLogFrame c v ell s-g.centralRadialTrunc c v N ell s‖≤C*(Real.exp (-ell))^N := by
  obtain ⟨A,hA,hZ⟩ := g.centralLogFrame_bound c v
  obtain ⟨M,hM,hF⟩ := g.centralLogPotential_bound c
  choose D hD htrunc using g.centralRadialTrunc_bound c v
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N=0
    · subst N
      exact ⟨A,hA,fun ell he s hs => by simpa only [g.centralRadialTrunc_zero,sub_zero,pow_zero,mul_one] using hZ ell s⟩
    have hN' : 0<N := Nat.pos_of_ne_zero hN
    obtain ⟨C₁,hC₁,hh₁⟩ := ih (N-1) (by omega)
    obtain ⟨C₂,hC₂,hh₂⟩ := ih (N-2) (by omega)
    obtain ⟨C₃,hC₃,hh₃⟩ := ih (N-3) (by omega)
    let C := 2*M*(C₁+2*C₂+C₃)*causalMomentConstant 0
    have hc := causalMomentConstant_nonneg 0
    refine ⟨C,by dsimp [C]; positivity,fun ell he s hs => ?_⟩
    let F := g.centralLogPotential c ell
    let z := g.centralLogFrame c v ell
    let Z := fun m => g.centralRadialTrunc c v m ell
    let r := Real.exp (-ell)
    have hr : 0<r := Real.exp_pos _
    have hterm (p : ℕ) (hp : 0<p) (E : ℝ) (hE : 0≤E)
        (hb : ∀ u≥1, ‖z u-Z (N-p) u‖≤E*r^(N-p))
        (π : State→ℂ) (hm : StronglyMeasurable (fun u => π (z u)))
        (hm' : StronglyMeasurable (fun u => π (Z (N-p) u)))
        (hπ : ∀ z, ‖π z‖≤‖z‖) (hsub : ∀ a b, π (a-b)=π a-π b) :
        ‖logRadialPower ell s p*(backwardLaplace p (fun u => F u*π (z u)) s-
          backwardLaplace p (fun u => F u*π (Z (N-p) u)) s)‖≤
          (2*M*E*causalMomentConstant 0)*r^N := by
      exact backward_radial_difference he hs hp N
        (g.centralLogPotential_cont c ell).stronglyMeasurable hm hm' hM hA (hD (N-p)) hE
        (fun u _ => hF ell u) (fun u _ => (hπ _).trans (hZ ell u))
        (fun u hu => (hπ _).trans (htrunc (N-p) ell he u hu))
        (fun u hu => by rw [← hsub]; exact (hπ _).trans (hb u hu))
    have h21 := hterm 2 (by decide) C₂ hC₂ (hh₂ ell he) Prod.fst
      (g.centralLogFrame_cont c v ell).fst.stronglyMeasurable
      (g.centralRadialTrunc_fst_meas c v (N-2) ell) norm_fst_le (fun a b => rfl)
    have h12 := hterm 1 (by decide) C₁ hC₁ (hh₁ ell he) Prod.snd
      (g.centralLogFrame_cont c v ell).snd.stronglyMeasurable
      (g.centralRadialTrunc_snd_meas c v (N-1) ell) norm_snd_le (fun a b => rfl)
    have h31 := hterm 3 (by decide) C₃ hC₃ (hh₃ ell he) Prod.fst
      (g.centralLogFrame_cont c v ell).fst.stronglyMeasurable
      (g.centralRadialTrunc_fst_meas c v (N-3) ell) norm_fst_le (fun a b => rfl)
    have h22 := hterm 2 (by decide) C₂ hC₂ (hh₂ ell he) Prod.snd
      (g.centralLogFrame_cont c v ell).snd.stronglyMeasurable
      (g.centralRadialTrunc_snd_meas c v (N-2) ell) norm_snd_le (fun a b => rfl)
    push_cast at h21 h12 h31 h22
    have hz := g.centralLogFrame_equation c v ell hs
    have hT := g.centralRadialTrunc_equation c v hN' he hs
    change ‖z s-Z N s‖≤C*r^N
    change max ‖(z s).1-(Z N s).1‖ ‖(z s).2-(Z N s).2‖≤_
    apply max_le
    · have h : (z s).1-(Z N s).1=
          logRadialPower ell s 2*(backwardLaplace 2 (fun u => F u*(z u).1) s-
            backwardLaplace 2 (fun u => F u*(Z (N-2) u).1) s)+
          logRadialPower ell s 1*(backwardLaplace 1 (fun u => F u*(z u).2) s-
            backwardLaplace 1 (fun u => F u*(Z (N-1) u).2) s) := by
        have h1 := congrArg Prod.fst hz
        have h2 := congrArg Prod.fst hT
        dsimp only at h1 h2
        change (z s).1=_ at h1
        change (Z N s).1=_ at h2
        -- rewrite only the two left-hand values, not the drivers
        linear_combination h1-h2
      rw [h]
      refine (norm_add_le _ _).trans ((add_le_add h21 h12).trans ?_)
      change 2*M*C₂*causalMomentConstant 0*r^N+2*M*C₁*causalMomentConstant 0*r^N≤C*r^N
      calc
        _ = (2*M*(C₁+C₂)*causalMomentConstant 0)*r^N := by ring
        _ ≤ _ := by
          dsimp [C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (show C₁+C₂≤C₁+2*C₂+C₃ by linarith) (by positivity : 0≤2*M)) hc) (pow_nonneg hr.le N)
    · have h : (z s).2-(Z N s).2=
          -(logRadialPower ell s 3*(backwardLaplace 3 (fun u => F u*(z u).1) s-
            backwardLaplace 3 (fun u => F u*(Z (N-3) u).1) s)+
          logRadialPower ell s 2*(backwardLaplace 2 (fun u => F u*(z u).2) s-
            backwardLaplace 2 (fun u => F u*(Z (N-2) u).2) s)) := by
        have h1 := congrArg Prod.snd hz
        have h2 := congrArg Prod.snd hT
        dsimp only at h1 h2
        change (z s).2=_ at h1
        change (Z N s).2=_ at h2
        linear_combination h1-h2
      rw [h,norm_neg]
      refine (norm_add_le _ _).trans ((add_le_add h31 h22).trans ?_)
      change 2*M*C₃*causalMomentConstant 0*r^N+2*M*C₂*causalMomentConstant 0*r^N≤C*r^N
      calc
        _ = (2*M*(C₃+C₂)*causalMomentConstant 0)*r^N := by ring
        _ ≤ _ := by
          dsimp [C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (show C₃+C₂≤C₁+2*C₂+C₃ by linarith) (by positivity : 0≤2*M)) hc) (pow_nonneg hr.le N)

end M15.Normalized.ComplexGeometry.LogGeometry
