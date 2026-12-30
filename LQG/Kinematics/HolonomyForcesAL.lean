import LQG.Kinematics.GeometricImageHaarGraph
/-! Normalized one-sided holonomy transport already forces preservation
of the entire AL measure. Gauge covariance also follows from the
concrete action at physical endpoints. Neither is an independent
law/axiom imposed on a candidate spatial lift. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory MeasureTheory.Measure GermDiff
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable (F:Point≃ₜPoint) (T:Pin.Seed→Pin.Seed) (localLift:Local F T)
include localLift
theorem geometry:HasGerms F:=fun c r s=>by obtain ⟨d,_,j⟩:=localLift c r s;exact ⟨d,j.image⟩
theorem mesh_values (M:Mesh.Grid) (z:Pin.Seed):
    Network.read M.path (T z)=Network.read (graphImage M F (geometry F T localLift)) z:=by
  funext i;change word [M.piece i] (T z)=word (pieces (meshRoute M F _ i)) z
  change hol (M.piece i) (T z)*1=_;rw [mul_one]
  exact (faithful_word T localLift (meshRoute M F _ i) z).symm
theorem observable (J:Finset Pin.Flag):Pin.restrict J ∘ T=(Mesh.rebuild J) ∘ Network.read (graphImage (Mesh.forFlags J) F (geometry F T localLift)):=by
  funext z;change Pin.restrict J (T z)=Mesh.rebuild J _
  rw [←Mesh.cofinal J (T z),mesh_values F T localLift]
theorem measurable_T:Measurable T:=by
  apply measurable_pi_iff.mpr;intro i
  let J:Finset Pin.Flag:={i};let j:J:=⟨i,Finset.mem_singleton_self _⟩
  have m:Measurable (Pin.restrict J ∘ T):=by rw [observable F T localLift];exact (Mesh.rebuild J).continuous.measurable.comp (Network.measured _)
  exact (measurable_pi_apply j).comp m
omit localLift in
theorem rebuild_law (J:Finset Pin.Flag):MeasurePreserving (Mesh.rebuild J) (graphHaar (Mesh.forFlags J).Atom) (graphHaar J):=by
  refine ⟨(Mesh.rebuild J).continuous.measurable,?_⟩
  rw [←(Mesh.forFlags J).measure.map_eq,Measure.map_map (Mesh.rebuild J).continuous.measurable (Network.measured _),
      show Mesh.rebuild J ∘ Network.read (Mesh.forFlags J).path=Pin.restrict J from funext (Mesh.cofinal J)]
  exact (Pin.restriction J).map_eq
theorem full_AL:MeasurePreserving T Pin.NZLaw Pin.NZLaw:=by
  let mt:=measurable_T F T localLift
  refine ⟨mt,Eq.symm ((isProjectiveLimit_infinitePi (fun _:Pin.Flag=>H)).unique ?_)⟩;intro J
  change (Pin.NZLaw.map T).map (Pin.restrict J)=graphHaar J
  rw [Measure.map_map (Pin.restriction J).measurable mt,observable F T localLift J]
  exact ((rebuild_law J).comp (image_law (Mesh.forFlags J) F (geometry F T localLift))).map_eq
#print axioms geometry
#print axioms full_AL
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
