import M15_V590M_WeakResponse

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

def realPhysicalH : HC →ₗ.[ℂ] HC :=
  schrodingerC (d.generator.potential c.re) (d.generator.C*(1+4*|c.re|))
    (d.generator.potential_cont c.re) (d.generator.potential_bound c.re)

theorem realPhysicalH_domain : (d.realPhysicalH.domain : Set HC) = SobolevH2C :=
  schrodingerC_domain_H2 _ _ _ _

theorem realPhysicalH_selfadjoint : IsSelfAdjoint d.realPhysicalH :=
  schrodingerC_selfadjoint _ _ _ _

theorem physicalH_real_eq (hc : c.im = 0) : d.physicalH = d.realPhysicalH := by
  apply LinearPMap.eq_of_eq_graph
  ext p
  simp only [LinearPMap.mem_graph_iff]
  have hdom : d.physicalH.domain = d.realPhysicalH.domain := by
    apply SetLike.coe_injective
    rw [d.physicalH_domain,d.realPhysicalH_domain]
  have haction (u : d.physicalH.domain) (v : d.realPhysicalH.domain) (he : u.val=v.val) :
      d.physicalH u=d.realPhysicalH v := by
    have hu : u.val ∈ SobolevH2C := by rw [← d.physicalH_domain]; exact u.property
    obtain ⟨du,ddu,h1,h2⟩ := hu
    have h1v : WeakDerivativeC v.val du := by rwa [← he]
    have hv := schrodingerC_weak_action (d.generator.potential c.re) (d.generator.C*(1+4*|c.re|))
      (d.generator.potential_cont c.re) (d.generator.potential_bound c.re) v du ddu h1v h2
    have hv' : d.realPhysicalH v = -ddu+multiplierC (d.generator.potential c.re) (d.generator.C*(1+4*|c.re|)) (d.generator.potential_cont c.re) (d.generator.potential_bound c.re) v.val := hv
    rw [d.physicalH_weak u du ddu h1 h2,hv']
    congr 1
    apply Lp.ext
    filter_upwards [d.potentialCLM_ae u.val,multiplierC_ae (d.generator.potential c.re)
      (d.generator.C*(1+4*|c.re|)) (d.generator.potential_cont c.re) (d.generator.potential_bound c.re) v.val] with x hx hy
    rw [hx,hy,he]
    have hreal : c = (c.re:ℂ) := by apply Complex.ext <;> simp [hc]
    have hpot : Parametric.physicalPotential d.generator.scatteringProfile 1 c x = (d.generator.potential c.re x:ℂ) := by
      change (d.generator.v x:ℂ)-1*c*(d.generator.W x:ℂ) = _
      rw [show (1:ℂ)*c*(d.generator.W x:ℂ) = 1*(c.re:ℂ)*(d.generator.W x:ℂ) from congrArg (fun z : ℂ => 1*z*(d.generator.W x:ℂ)) hreal]
      simp [Generator.potential]
    rw [hpot]
  constructor
  · rintro ⟨u,hu,hp⟩
    let v : d.realPhysicalH.domain := ⟨u.val,hdom ▸ u.property⟩
    exact ⟨v,hu,(haction u v rfl).symm.trans hp⟩
  · rintro ⟨v,hv,hp⟩
    let u : d.physicalH.domain := ⟨v.val,hdom.symm ▸ v.property⟩
    exact ⟨u,hv,(haction u v rfl).trans hp⟩

theorem physicalH_selfadjoint (hc : c.im=0) : IsSelfAdjoint d.physicalH := by
  rw [d.physicalH_real_eq hc]
  exact d.realPhysicalH_selfadjoint

end M15.Normalized.ComplexGeometry.CentralData
