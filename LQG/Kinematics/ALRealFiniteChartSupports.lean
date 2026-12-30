import LQG.Kinematics.PathAtlasMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
/-! The exact supports K_J are compact *word images* of the true
independent elementary links, not the entire raw SU(2)^J when
parametrizations, subarcs and reversals are jointly queried. -/
noncomputable section
open Set Filter MeasureTheory
namespace LQG.Kinematics.Graph.Refine
namespace Block
@[instance_reducible] def chartTopo:(a:Block)→TopologicalSpace a.Config
 | .empty=>inferInstanceAs (TopologicalSpace Unit)
 | .edge=>inferInstanceAs (TopologicalSpace SU2)
 | .pair a b=>
   letI:=chartTopo a;letI:=chartTopo b
   inferInstanceAs (TopologicalSpace (a.Config×b.Config))
instance blockTopology (a:Block):TopologicalSpace a.Config:=chartTopo a
instance blockCompact (a:Block):CompactSpace a.Config:=by
 induction a with
 | empty=>exact inferInstanceAs (CompactSpace Unit)
 | edge=>exact inferInstanceAs (CompactSpace SU2)
 | pair a b ha hb=>exact inferInstanceAs (CompactSpace (a.Config×b.Config))
instance blockSecond (a:Block):SecondCountableTopology a.Config:=by
 induction a with
 | empty=>exact inferInstanceAs (SecondCountableTopology Unit)
 | edge=>exact inferInstanceAs (SecondCountableTopology SU2)
 | pair a b ha hb=>exact inferInstanceAs (SecondCountableTopology (a.Config×b.Config))
instance blockBorel (a:Block):BorelSpace a.Config:=by
 induction a with
 | empty=>exact inferInstanceAs (BorelSpace Unit)
 | edge=>exact su2Borel
 | pair a b ha hb=>exact inferInstanceAs (BorelSpace (a.Config×b.Config))
instance openPositive (a:Block):a.law.IsOpenPosMeasure:=by
 induction a with
 | empty=>
   change (Measure.dirac (():Unit)).IsOpenPosMeasure
   constructor;intro U h nonempty
   obtain ⟨u,hu⟩:=nonempty;cases u
   simp [Measure.dirac_apply' _ h.measurableSet,hu]
 | edge=>exact inferInstanceAs H.IsOpenPosMeasure
 | pair a b ha hb=>exact inferInstanceAs (a.law.prod b.law).IsOpenPosMeasure
end Block
theorem Word.continuous_evaluation {b:Block}(w:Word b):Continuous w.eval:=by
 induction w with
 | link=>exact continuous_id
 | trivial=>exact continuous_const
 | left _ h=>exact h.comp continuous_fst
 | right _ h=>exact h.comp continuous_snd
 | inv _ h=>exact h.inv
 | mul _ _ h j=>exact h.mul j
namespace Chart
variable {T:Type*}(c:Chart T)
theorem continuous_register:Continuous c.observe:=continuous_pi fun i=>(c.path i).continuous_evaluation
def compatibleImage:Set (T→SU2):=Set.range c.observe
theorem compact_image:IsCompact c.compatibleImage:=isCompact_range c.continuous_register
theorem full_image [Countable T]:c.compatibleImage ∈ ae c.law:=by
 change c.compatibleImage∈ae (c.edges.law.map c.observe)
 rw [mem_ae_map_iff c.meas.aemeasurable c.compact_image.isClosed.measurableSet]
 exact Filter.Eventually.of_forall fun x=>⟨x,rfl⟩
theorem open_positive [Countable T](U:Set (T→SU2))(op:IsOpen U)
 (hit:∃z∈c.compatibleImage,z∈U):0<c.law U:=by
 obtain ⟨_,⟨z,rfl⟩,hz⟩:=hit
 rw [law,Measure.map_apply c.meas op.measurableSet]
 exact (op.preimage c.continuous_register).measure_pos _ ⟨z,hz⟩
end Chart
end LQG.Kinematics.Graph.Refine
