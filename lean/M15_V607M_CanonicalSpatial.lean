import M15_V607L_SpatialFiniteParts

/-! Deterministic integral subtraction at basepoint 1. Neither the
recursion nor its counterterm constants depend on frequency. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def canonicalSpatialModel (v : State) : ℕ → ℕ → ℝ → State
  | 0, _ => fun _ => v
  | m+1, p =>
    let F := canonicalSpatialModel v m (p+3)
    let N := p+3*m+1
    let H := fun s => g.zeroKernelApprox c N s (F s)
    let l := g.energyCoordinateCoefficient c v 1 (m+1) +
      ∫ s in Ioi (1:ℝ), g.zeroKernel c s (g.energyCoordinateCoefficient c v s m)-H s
    fun t => (∫ s in (1:ℝ)..t,H s)+l

theorem canonicalSpatialModel_accuracy (v : State) (m : ℕ) :
    ∀ p : ℕ, 0<p →
      SpatialModel (g.zeroKernelApprox c) v m (g.canonicalSpatialModel c v m p) ∧
      Continuous (g.canonicalSpatialModel c v m p) ∧ ∃ C : ℝ, 0≤C ∧ ∀ t≥1,
        ‖g.energyCoordinateCoefficient c v t m-g.canonicalSpatialModel c v m p t‖≤C/t^p := by
  obtain ⟨K,hK,hKern⟩ := g.zeroKernel_polynomial_bound c
  induction m with
  | zero =>
    intro p hp
    exact ⟨SpatialModel.zero,continuous_const,0,le_rfl,
      fun _ _ => by simp [g.energyCoordinateCoefficient_zero,canonicalSpatialModel]⟩
  | succ m ih =>
    intro p hp
    let F := g.canonicalSpatialModel c v m (p+3)
    obtain ⟨hModel,hF,C,hC,herr⟩ := ih (p+3) (by omega)
    change Continuous F at hF
    change ∀ t≥1, ‖g.energyCoordinateCoefficient c v t m-F t‖≤C/t^(p+3) at herr
    obtain ⟨A,hA,hgrowth⟩ := g.energyCoordinate_polynomial_growth c v m
    let N := p+3*m+1
    obtain ⟨D,hD,hKapprox⟩ := g.zeroKernelApprox_all_orders c N
    let E := 4*K*C+D*(A+C)
    have hE : 0≤E := by dsimp [E]; positivity
    have hdriver (t : ℝ) (ht : 1≤t) :
        ‖g.zeroKernel c t (g.energyCoordinateCoefficient c v t m)-
           g.zeroKernelApprox c N t (F t)‖≤E/t^(p+1) := by
      have ht0 : 0<t := zero_lt_one.trans_le ht
      let u := g.energyCoordinateCoefficient c v t m
      have hFgrowth : ‖F t‖≤(A+C)*t^(3*m) := by
        have h := norm_sub_le_norm_sub_add_norm_sub (F t) u 0
        rw [sub_zero,sub_zero,norm_sub_rev] at h
        have hcc := (herr t ht).trans (div_le_self hC (one_le_pow₀ ht))
        calc
          _ ≤ C+A*t^(3*m) := h.trans (add_le_add hcc (hgrowth t ht))
          _ ≤ C*t^(3*m)+A*t^(3*m) := add_le_add_right
            (le_mul_of_one_le_right hC (one_le_pow₀ ht)) _
          _ = _ := by ring
      have h1 : ‖g.zeroKernel c t (u-F t)‖≤4*K*C/t^(p+1) := by
        refine (hKern t ht0.le _).trans ?_
        calc
          _ ≤ K*(2*t)^2*(C/t^(p+3)) := by
            have hh : 1+t≤2*t := by linarith
            gcongr
            exact herr t ht
          _ = _ := by rw [show p+3=(p+1)+2 by omega,pow_add]; field_simp [ht0.ne']; ring
      have h2 : ‖g.zeroKernel c t (F t)-g.zeroKernelApprox c N t (F t)‖≤D*(A+C)/t^(p+1) := by
        refine (hKapprox t ht _).trans ?_
        calc
          _ ≤ D/t^N*((A+C)*t^(3*m)) := mul_le_mul_of_nonneg_left hFgrowth (by positivity)
          _ = _ := by
            dsimp [N]
            rw [show p+3*m+1=(p+1)+3*m by omega,pow_add]
            field_simp [ht0.ne'] <;> ring
      change ‖g.zeroKernel c t u-g.zeroKernelApprox c N t (F t)‖≤_
      rw [show g.zeroKernel c t u-g.zeroKernelApprox c N t (F t)=
        g.zeroKernel c t (u-F t)+(g.zeroKernel c t (F t)-g.zeroKernelApprox c N t (F t)) by rw [map_sub]; abel]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [E]; ring))
    obtain ⟨l,hl,hlim,hrem⟩ := g.spatial_finite_part_step c v m N p hp hF hE hdriver
    have heq : g.canonicalSpatialModel c v (m+1) p =
        fun t => (∫ s in (1:ℝ)..t,g.zeroKernelApprox c N s (F s))+l := by
      rw [hl]
      rfl
    rw [heq]
    exact ⟨SpatialModel.succ hModel N l,
      (intervalIntegral.continuous_primitive
        (fun a b => (g.zeroKernelApprox_cont c N F hF).intervalIntegrable a b) _).add continuous_const,
      E/(p:ℝ),by positivity,fun t ht => (hrem t ht).trans_eq (by ring)⟩

/-- Any two requested accuracies give the same asymptotic model up
to the smaller prescribed radial error. -/
theorem canonicalSpatialModel_coherent (v : State) (m p q : ℕ)
    (hp : 0<p) (hq : 0<q) :
    ∃ C : ℝ, 0≤C ∧ ∀ t≥1,
      ‖g.canonicalSpatialModel c v m p t-g.canonicalSpatialModel c v m q t‖≤C/t^(min p q) := by
  obtain ⟨_,_,A,hA,ha⟩ := g.canonicalSpatialModel_accuracy c v m p hp
  obtain ⟨_,_,B,hB,hb⟩ := g.canonicalSpatialModel_accuracy c v m q hq
  refine ⟨A+B,by positivity,fun t ht => ?_⟩
  let u := g.energyCoordinateCoefficient c v t m
  have h := norm_sub_le_norm_sub_add_norm_sub (g.canonicalSpatialModel c v m p t) u
    (g.canonicalSpatialModel c v m q t)
  rw [norm_sub_rev _ u] at h
  refine h.trans ((add_le_add (ha t ht) (hb t ht)).trans ?_)
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_right₀ ht (min_le_left _ _)))
    (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ ht (min_le_right _ _)))

/-- Uniqueness of the subtraction constant for an already fixed driver. -/
theorem canonicalSpatialModel_unique_constant (v : State) (m p : ℕ)
    (hp : 0<p) (l : State)
    (h : Tendsto (fun t => g.energyCoordinateCoefficient c v t (m+1)-
      ∫ s in (1:ℝ)..t,g.zeroKernelApprox c (p+3*m+1) s
        (g.canonicalSpatialModel c v m (p+3) s)) atTop (𝓝 l)) :
    l=g.canonicalSpatialModel c v (m+1) p 1 := by
  obtain ⟨_,_,C,hC,hb⟩ := g.canonicalSpatialModel_accuracy c v (m+1) p hp
  have hn : Tendsto (fun t : ℝ => ‖g.energyCoordinateCoefficient c v t (m+1)-
      g.canonicalSpatialModel c v (m+1) p t‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop (1:ℝ)).mono hb)
    have hP : Tendsto (fun t : ℝ => t^p) atTop atTop := tendsto_pow_atTop hp.ne'
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hP).const_mul C)
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have heq : ∀ t : ℝ, g.energyCoordinateCoefficient c v t (m+1)-
      (∫ s in (1:ℝ)..t,g.zeroKernelApprox c (p+3*m+1) s
        (g.canonicalSpatialModel c v m (p+3) s)) =
      (g.energyCoordinateCoefficient c v t (m+1)-g.canonicalSpatialModel c v (m+1) p t)+
        g.canonicalSpatialModel c v (m+1) p 1 := by
    intro t
    simp only [canonicalSpatialModel,intervalIntegral.integral_same,zero_add]
    abel
  have hh := (hz.add_const (g.canonicalSpatialModel c v (m+1) p 1)).congr (fun t => (heq t).symm)
  rw [zero_add] at hh
  exact tendsto_nhds_unique h hh

end M15.Normalized.ComplexGeometry.LogGeometry
