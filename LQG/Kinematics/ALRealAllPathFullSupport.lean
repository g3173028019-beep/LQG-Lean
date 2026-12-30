import LQG.Kinematics.ALRealManifoldRadonMarginals
import LQG.Kinematics.ALRealFiniteChartSupports
import Mathlib.MeasureTheory.Measure.Support
/-! The new compact Radon realization puts mass one on the genuine
simultaneous projective path space, on a general spatial manifold.
The conull support property uses regularity, not a nonexistent
countably additive rule for uncountably many null sets. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LQG.Kinematics.Graph.ManifoldAL.RadonModel
open LQG.Kinematics.AnalyticMesh.ManifoldReal
attribute [local instance] completeSigma completeBorel completeCompact completeT2
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def C:Set (Whole M):={x|∀J:Finset (Arc M),finiteRead J x∈(chart J).compatibleImage}
theorem C_closed:IsClosed (C (M:=M)):=by
 change IsClosed {x | ∀J:Finset (Arc M),x∈finiteRead J ⁻¹' (chart J).compatibleImage}
 simp only [Set.setOf_forall]
 exact isClosed_iInter fun J=>(chart J).compact_image.isClosed.preimage (read_cont J)
theorem on_support_compatible {x:Whole M}(inside:x∈(measure (M:=M)).support):x∈C:=by
 intro J
 have old: (chart J).compatibleImage∈ae (measure.map (finiteRead J)):=
   (actual_matrix_marginal J).symm ▸ (chart J).full_image
 have pulled:finiteRead J ⁻¹' (chart J).compatibleImage∈ae measure:=
   (mem_ae_map_iff (read_cont J).aemeasurable (chart J).compact_image.isClosed.measurableSet).1 old
 exact Measure.support_subset_of_isClosed
   ((chart J).compact_image.isClosed.preimage (read_cont J)) pulled inside
theorem all_simultaneous:C (M:=M)∈ae (measure (M:=M)):=
 Filter.mem_of_superset Measure.support_mem_ae_of_regular (fun _ h=>on_support_compatible h)
theorem C_full:(measure (M:=M)) C=1:=(prob_compl_eq_zero_iff (C_closed (M:=M)).measurableSet).1 all_simultaneous
theorem pos_neighborhood {x:Whole M}(good:x∈C){U:Set (Whole M)}(op:IsOpen U)(member:x∈U):
 0<measure U:=by
 classical
 have op':IsOpen (ULift.up ⁻¹' U):=op.preimage continuous_uliftUp
 obtain ⟨J,u,localOpen,contained⟩:=(isOpen_pi_iff.1 op') x.down member
 let V:Set (J→SU2):={a|∀i:J,a i∈u i}
 have ov:IsOpen V:=by
   change IsOpen {a:J→SU2|∀i:J,a i∈u i}
   simp only [Set.setOf_forall]
   exact isOpen_iInter_of_finite fun i=>(localOpen i i.2).1.preimage (continuous_apply i)
 have hr:finiteRead J x∈V:=fun i=>(localOpen i i.2).2
 have pos:0<(chart J).law V:=(chart J).open_positive V ov ⟨_,good J,hr⟩
 rw [← actual_matrix_marginal J,Measure.map_apply (read_cont J).measurable ov.measurableSet] at pos
 refine lt_of_lt_of_le pos (measure_mono ?_)
 intro y hy
 exact contained (fun i hi=>hy ⟨i,hi⟩)
theorem exact_support:(measure (M:=M)).support=C:=by
 apply Set.Subset.antisymm (fun _ h=>on_support_compatible h)
 intro x hx
 rw [Measure.support_eq_forall_isOpen]
 exact fun U hU op=>pos_neighborhood hx op hU
end LQG.Kinematics.Graph.ManifoldAL.RadonModel
