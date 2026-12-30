import LQG.Kinematics.CurvedGaussSector
import LQG.Kinematics.CurvedFiniteUniqueness
/-! Genuine spin Fourier coordinates on mixed analytic/straight
graphs. Overlaps are first reconstructed from a common adapted graph,
and no separability is assumed for the full spatial Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.SpinChart
open MeasureTheory MeasureTheory.Measure PL
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Idx (B:Finset Edge):=PL.Atoms (Jof B) ⊕ (Tof B).Atom
def edge (B:Finset Edge):Idx B→Edge
  | .inl i=>.inl ((canonicalGrid (Jof B)).segment i)
  | .inr j=>(Tof B).cell j
def flat (B:Finset Edge) (a:Edge→SU2) (i:Idx B):SU2:=a (edge B i)
theorem flat_law (B:Finset Edge):MeasurePreserving (flat B) Curved.law (graphHaar (Idx B)):=by
  have m:MeasurePreserving (fun a:Edge→SU2=>((canonicalGrid (Jof B)).flat (straightPart a),(Tof B).read a))
      Curved.law ((graphHaar (PL.Atoms (Jof B))).prod (graphHaar (Tof B).Atom)):=by
    have H:=((finiteMP (Jof B)).prod (MeasurePreserving.id (Infinite.edgeLaw (Tof B).Atom))).comp (Tof B).mixed_law
    simpa only [Infinite.edgeLaw,infinitePi_eq_pi,graphHaar,Function.comp_def,Prod.map,id_eq] using H
  convert (measurePreserving_sumPiEquivProdPi_symm (fun _:Idx B=>H)).comp m using 1
  funext a i;rcases i with i|i <;> rfl
  unfold graphHaar;congr 1
def sample (B:Finset Edge) (z:Idx B→SU2):B→SU2:=rebuildAll B ((fun k i=>z (.inl ⟨k,i⟩)),fun i=>z (.inr i))
theorem sample_meas (B:Finset Edge):Measurable (sample B):=
  (rebuildAll_meas B).comp ((measurable_pi_iff.mpr (fun k=>measurable_pi_iff.mpr (fun i=>measurable_pi_apply (Sum.inl ⟨k,i⟩:Idx B)))).prodMk
    (measurable_pi_iff.mpr (fun i=>measurable_pi_apply (Sum.inr i:Idx B))))
theorem correct (B:Finset Edge):B.restrict (π:=fun _:Edge=>SU2)=ᵐ[Curved.law] sample B ∘ flat B:=by
  have col:CollinearLaw (Curved.law.map straightPart):=by rw [straight_law.map_eq];exact law_collinear
  exact reconstruct_all col true_arcs B
def pull (B:Finset Edge):Space (Idx B)→ₗᵢ[ℂ]Curved.Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (flat_law B)
abbrev Mode:=(B:Finset Edge) × (Idx B→Spin.Label)
def wave (m:Mode):Curved.Hilbert:=pull m.1 (Spin.PW.state _ m.2)
def waves:=Submodule.span ℂ (Set.range wave)
theorem finite_contained (B:Finset Edge) (v:Space (Idx B)):pull B v∈waves.topologicalClosure:=by
  let M:=waves.topologicalClosure.comap (pull B).toLinearMap
  have inc:Submodule.span ℂ (Set.range (Spin.PW.state (Idx B))) ≤ M:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩;exact waves.le_topologicalClosure (Submodule.subset_span ⟨⟨B,p⟩,rfl⟩)
  have closed:IsClosed (M:Set (Space (Idx B))):=waves.isClosed_topologicalClosure.preimage (pull B).continuous
  exact Submodule.topologicalClosure_minimal _ inc closed (Spin.PW.state_total (Idx B) (show v∈⊤ from trivial))
theorem cylinder_pull (B:Finset Edge) (T:Set (B→SU2)) (m:MeasurableSet T):
    indicatorConstLp 2 (m.cylinder B) (measure_ne_top Curved.law _) (1:ℂ)=
      pull B (indicatorConstLp 2 (sample_meas B m) (measure_ne_top (graphHaar _) _) (1:ℂ)):=by
  let f:=indicatorConstLp 2 (sample_meas B m) (measure_ne_top (graphHaar _) _) (1:ℂ)
  have hf:⇑f =ᵐ[graphHaar (Idx B)] (sample B ⁻¹' T).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  have hq:=(flat_law B).quasiMeasurePreserving.ae_eq_comp hf
  have hp:=Lp.coeFn_compMeasurePreserving f (flat_law B)
  have hc:⇑(indicatorConstLp 2 (m.cylinder B) (measure_ne_top Curved.law _) (1:ℂ)) =ᵐ[Curved.law]
    (cylinder B T).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [hc,hp,hq,correct B] with a v w e r
  change _=(Lp.compMeasurePreserving _ (flat_law B) f) a
  rw [v,w,e]
  change (cylinder B T).indicator (fun _=>(1:ℂ)) a=(sample B ⁻¹' T).indicator (fun _=>(1:ℂ)) (flat B a)
  change B.restrict a=sample B (flat B a) at r
  have iff:a∈cylinder B T ↔ flat B a∈sample B ⁻¹' T:=by change B.restrict a∈T ↔ sample B (flat B a)∈T;rw [r]
  by_cases yes:a∈cylinder B T
  · rw [Set.indicator_of_mem yes,Set.indicator_of_mem (iff.mp yes)]
  · rw [Set.indicator_of_notMem yes,Set.indicator_of_notMem (mt iff.mpr yes)]
theorem total:waves.topologicalClosure=⊤:=by
  rw [←waves.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
  apply LQG.Kinematics.Cyl.total_of_cylinders
  intro S h;obtain ⟨B,T,m,rfl⟩:=(mem_measurableCylinders S).mp h
  rw [cylinder_pull B T m];exact finite_contained _ _
#print axioms flat_law
#print axioms correct
#print axioms total
end LQG.Kinematics.Graph.Curved.SpinChart
