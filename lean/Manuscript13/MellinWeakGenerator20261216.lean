import Manuscript13.MellinDilationGenerator20261129
import Manuscript13.EllisWeakSobolev20261127

/-! Identification of the actual maximal Mellin graph with the weak
derivative in logarithmic coordinates, using the previously certified
tempered-distribution Fourier derivative. No new Stone theorem. -/
open MeasureTheory Set Filter SchwartzMap FourierTransform
open scoped Topology ENNReal FourierTransform LineDeriv
namespace Manuscript13.MellinWeakGenerator20261216
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure logUnitary logL2_ae)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129
open Manuscript13.EllisWeakSobolev20261127 (TD embed weakD dSymbol dSymbol_growth fourier_embed fourier_weakD distribution_mul_ae distribution_mul_of_ae)

theorem generatorSymbol_weak (x : ℝ) : generatorSymbol x = dSymbol x := by
  unfold generatorSymbol dSymbol
  push_cast
  ring

theorem mellin_log_fourier (f : H expMeasure) :
    mellinFourier f = Manuscript13.EllisComplexResolvent20261127.fourier (logUnitary f) := rfl

def logWeakGraph (f g : H expMeasure) : Prop :=
  weakD (embed (logUnitary f)) = embed (logUnitary g)

theorem generatorGraph_iff_logWeak (f g : H expMeasure) :
    generatorGraph f g ↔ logWeakGraph f g := by
  unfold logWeakGraph generatorGraph
  constructor
  · intro h
    apply (fourierEquiv ℂ TD).injective
    change 𝓕 (weakD (embed (logUnitary f))) = 𝓕 (embed (logUnitary g))
    rw [fourier_weakD,fourier_embed,fourier_embed]
    apply distribution_mul_of_ae dSymbol dSymbol_growth
    simpa only [← mellin_log_fourier,← generatorSymbol_weak] using h
  · intro h
    have he := congrArg (fun z : TD => 𝓕 z) h
    rw [fourier_weakD,fourier_embed,fourier_embed] at he
    have hae := distribution_mul_ae dSymbol dSymbol_growth
      (by unfold dSymbol; fun_prop) _ _ he
    simpa only [← mellin_log_fourier,← generatorSymbol_weak] using hae

def maximalDomain : Set (H expMeasure) := {f | ∃ g, generatorGraph f g}

theorem maximalDomain_memLp (f : H expMeasure) :
    f ∈ maximalDomain ↔ MemLp (fun x => generatorSymbol x*mellinFourier f x) 2 volume := by
  constructor
  · rintro ⟨g,hg⟩
    exact MemLp.ae_eq hg.symm (Lp.memLp (mellinFourier g))
  · intro h
    let g := mellinFourier.symm (h.toLp _)
    refine ⟨g,?_⟩
    unfold generatorGraph
    have he : mellinFourier g = h.toLp _ := mellinFourier.apply_symm_apply _
    rw [he]
    exact h.coeFn_toLp.symm

theorem maximalDomain_weak (f : H expMeasure) :
    f ∈ maximalDomain ↔ ∃ g, logWeakGraph f g := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,(generatorGraph_iff_logWeak f g).mp hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,(generatorGraph_iff_logWeak f g).mpr hg⟩

theorem generatorGraph_zero : generatorGraph (0:H expMeasure) 0 := by
  unfold generatorGraph
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := (2:ℝ≥0∞)) (μ := (volume : Measure ℝ))] with x hx
  simp [hx]

theorem generatorGraph_add (f g u v : H expMeasure)
    (hf : generatorGraph f u) (hg : generatorGraph g v) :
    generatorGraph (f+g) (u+v) := by
  unfold generatorGraph at *
  rw [map_add,map_add]
  filter_upwards [hf,hg,Lp.coeFn_add (mellinFourier f) (mellinFourier g),
    Lp.coeFn_add (mellinFourier u) (mellinFourier v)] with x h1 h2 h3 h4
  rw [h3,h4]
  change generatorSymbol x*(mellinFourier f x+mellinFourier g x) = mellinFourier u x+mellinFourier v x
  rw [← h1,← h2,mul_add]

theorem generatorGraph_smul (c : ℂ) (f g : H expMeasure)
    (h : generatorGraph f g) : generatorGraph (c • f) (c • g) := by
  unfold generatorGraph at *
  rw [map_smul,map_smul]
  filter_upwards [h,Lp.coeFn_smul c (mellinFourier f),Lp.coeFn_smul c (mellinFourier g)] with x h1 h2 h3
  rw [h2,h3]
  change generatorSymbol x*(c*mellinFourier f x) = c*mellinFourier g x
  rw [← h1]
  change generatorSymbol x*(c*mellinFourier f x) = c*(generatorSymbol x*mellinFourier f x)
  ring

theorem generatorGraph_neg (f g : H expMeasure) (h : generatorGraph f g) :
    generatorGraph (-f) (-g) := by
  simpa using generatorGraph_smul (-1:ℂ) f g h

theorem generatorGraph_sub (f g u v : H expMeasure)
    (hf : generatorGraph f u) (hg : generatorGraph g v) :
    generatorGraph (f-g) (u-v) := by
  simpa only [sub_eq_add_neg] using generatorGraph_add f (-g) u (-v) hf (generatorGraph_neg g v hg)

def domainSubmodule : Submodule ℂ (H expMeasure) where
  carrier := maximalDomain
  zero_mem' := ⟨0,generatorGraph_zero⟩
  add_mem' := by
    rintro f g ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,generatorGraph_add f g u v hu hv⟩
  smul_mem' := by
    rintro c f ⟨g,hg⟩
    exact ⟨c • g,generatorGraph_smul c f g hg⟩

def generatorValue (f : domainSubmodule) : H expMeasure := Classical.choose f.property

theorem generatorValue_graph (f : domainSubmodule) : generatorGraph f.1 (generatorValue f) :=
  Classical.choose_spec f.property

theorem generatorValue_unique (f : domainSubmodule) (g : H expMeasure)
    (h : generatorGraph f.1 g) : generatorValue f = g :=
  generatorGraph_singlevalued f.1 _ _ (generatorValue_graph f) h

def maximalGenerator : domainSubmodule →ₗ[ℂ] H expMeasure where
  toFun := generatorValue
  map_add' f g := by
    apply generatorValue_unique
    exact generatorGraph_add f.1 g.1 _ _ (generatorValue_graph f) (generatorValue_graph g)
  map_smul' c f := by
    apply generatorValue_unique
    exact generatorGraph_smul c f.1 _ (generatorValue_graph f)

theorem maximalGenerator_weak (f : domainSubmodule) :
    weakD (embed (logUnitary f.1)) = embed (logUnitary (maximalGenerator f)) :=
  (generatorGraph_iff_logWeak _ _).mp (generatorValue_graph f)

theorem maximalGenerator_graph_eq :
    {p : H expMeasure × H expMeasure | ∃ f : domainSubmodule,
      p.1 = f.1 ∧ p.2 = maximalGenerator f} =
    {p : H expMeasure × H expMeasure | generatorGraph p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨f,h1,h2⟩
    change generatorGraph p.1 p.2
    rw [h1,h2]
    exact generatorValue_graph f
  · intro hp
    let f : domainSubmodule := ⟨p.1,⟨p.2,hp⟩⟩
    exact ⟨f,rfl,(generatorValue_unique f p.2 hp).symm⟩

theorem maximalGenerator_closed :
    IsClosed {p : H expMeasure × H expMeasure | ∃ f : domainSubmodule,
      p.1 = f.1 ∧ p.2 = maximalGenerator f} := by
  rw [maximalGenerator_graph_eq]
  exact generatorGraph_closed

theorem inverse_mem_domain (f : H expMeasure) : generatorInverse f ∈ maximalDomain :=
  ⟨_,generator_resolvent_graph f⟩

theorem inverse_range_eq : Set.range generatorInverse = maximalDomain := by
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact inverse_mem_domain u
  · rintro ⟨g,hg⟩
    exact ⟨f-g,((graph_iff_inverse f g).mp hg).symm⟩

def resolventIntoDomain (f : H expMeasure) : domainSubmodule :=
  ⟨generatorInverse f,inverse_mem_domain f⟩

theorem resolvent_generator_value (f : H expMeasure) :
    maximalGenerator (resolventIntoDomain f) = generatorInverse f-f :=
  generatorValue_unique _ _ (generator_resolvent_graph f)

theorem identity_minus_generator_inverse (f : H expMeasure) :
    (resolventIntoDomain f).1-maximalGenerator (resolventIntoDomain f) = f := by
  rw [resolvent_generator_value]
  change generatorInverse f-(generatorInverse f-f)=f
  abel

end
end Manuscript13.MellinWeakGenerator20261216
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorSymbol_weak
#print axioms Manuscript13.MellinWeakGenerator20261216.mellin_log_fourier
#print axioms Manuscript13.MellinWeakGenerator20261216.logWeakGraph
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_iff_logWeak
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalDomain
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalDomain_memLp
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalDomain_weak
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_zero
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_add
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_smul
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_neg
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorGraph_sub
#print axioms Manuscript13.MellinWeakGenerator20261216.domainSubmodule
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorValue
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorValue_graph
#print axioms Manuscript13.MellinWeakGenerator20261216.generatorValue_unique
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalGenerator
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalGenerator_weak
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalGenerator_graph_eq
#print axioms Manuscript13.MellinWeakGenerator20261216.maximalGenerator_closed
#print axioms Manuscript13.MellinWeakGenerator20261216.inverse_mem_domain
#print axioms Manuscript13.MellinWeakGenerator20261216.inverse_range_eq
#print axioms Manuscript13.MellinWeakGenerator20261216.resolventIntoDomain
#print axioms Manuscript13.MellinWeakGenerator20261216.resolvent_generator_value
#print axioms Manuscript13.MellinWeakGenerator20261216.identity_minus_generator_inverse
