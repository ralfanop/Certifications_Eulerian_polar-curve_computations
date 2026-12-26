import M15_V590M_WeightedGreen
import M15_Jost540_ComplexSobolev
import M15_Jost522_WeightedOperator

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology MeasureTheory
open scoped ENNReal ContDiff
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def potentialCLM : HC →L[ℂ] HC :=
  weightedMul (Parametric.physicalPotential d.generator.scatteringProfile 1 c)
    (Parametric.physicalPotential_cont d.generator.scatteringProfile 1 c).stronglyMeasurable
    (d.generator.C*(1+4*‖c‖)) d.potential_bound_complex

theorem potentialCLM_ae (f : HC) :
    (fun x => d.potentialCLM f x) =ᵐ[volume]
      fun x => Parametric.physicalPotential d.generator.scatteringProfile 1 c x*f x :=
  weightedMul_ae _ _ _ _ f

def freeH : HC →ₗ.[ℂ] HC :=
  schrodingerC (fun _ => 0) 0 continuous_const (fun _ => by simp)

theorem freeH_domain : (freeH.domain : Set HC) = SobolevH2C := schrodingerC_domain_H2 _ _ _ _

theorem freeH_closed : IsClosed (freeH.graph : Set (HC × HC)) := schrodingerC_closed _ _ _ _

theorem freeH_dense : Dense (freeH.domain : Set HC) := schrodingerC_dense _ _ _ _

def physicalH : HC →ₗ.[ℂ] HC := d.potentialCLM.toLinearMap +ᵥ freeH

theorem physicalH_domain : (d.physicalH.domain : Set HC) = SobolevH2C := freeH_domain

theorem physicalH_dense : Dense (d.physicalH.domain : Set HC) := freeH_dense

theorem physicalH_closed : IsClosed (d.physicalH.graph : Set (HC × HC)) := by
  have he : (d.physicalH.graph : Set (HC × HC)) =
      (fun p : HC × HC => (p.1,p.2-d.potentialCLM p.1)) ⁻¹' (freeH.graph : Set (HC × HC)) := by
    ext p
    simp only [Set.mem_preimage,SetLike.mem_coe,LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨u,hu,hval⟩
      refine ⟨u,hu,?_⟩
      change d.potentialCLM u.val + freeH u = p.2 at hval
      rw [← hu,← hval,add_sub_cancel_left]
    · rintro ⟨u,hu,hval⟩
      refine ⟨u,hu,?_⟩
      change d.potentialCLM u.val+freeH u=p.2
      rw [hu,hval]; abel
  rw [he]
  exact freeH_closed.preimage (continuous_fst.prodMk (continuous_snd.sub (d.potentialCLM.continuous.comp continuous_fst)))

theorem physicalH_weak (u : d.physicalH.domain) (du ddu : HC)
    (h1 : WeakDerivativeC u.val du) (h2 : WeakDerivativeC du ddu) :
    d.physicalH u = -ddu+d.potentialCLM u.val := by
  change d.potentialCLM u.val+freeH u = _
  have h := schrodingerC_weak_action (fun _ => 0) 0 continuous_const (fun _ => by simp) u du ddu h1 h2
  have hz : multiplierC (fun _ => 0) 0 continuous_const (fun _ => by simp) u.val = 0 := by
    apply Lp.ext
    filter_upwards [multiplierC_ae (fun _ => 0) 0 continuous_const (fun _ => by simp) u.val,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hx0
    simp [hx,hx0]
  rw [hz,add_zero] at h
  rw [show freeH u = -ddu from h,add_comm]

theorem physicalH_distribution_domain (f : HC) :
    f ∈ d.physicalH.domain ↔ ∃ df ddf : HC,
      (∀ g : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
        (∫ x, g x*df x)+(∫ x, deriv g x*f x)=0) ∧
      (∀ g : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
        (∫ x, g x*ddf x)+(∫ x, deriv g x*df x)=0) :=
  schrodingerC_distribution_domain (fun _ => 0) 0 continuous_const (fun _ => by simp) f

end M15.Normalized.ComplexGeometry.CentralData
