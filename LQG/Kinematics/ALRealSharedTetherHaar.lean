import LQG.Kinematics.HaarRefinement
import LQG.Kinematics.ALBasedShrinkingGraph
import Mathlib.MeasureTheory.Measure.Prod
/-! The conditional law of a finite bank of genuinely based loops
keeps the entire radial tree sample. Different paths to the same
root may share edges and need not be independent of one another. -/
noncomputable section
open Set Filter MeasureTheory Function
namespace LQG.Kinematics.Graph.RootedPetals
variable {X K:Type*}[MeasurableSpace X][Fintype K](ρ:Measure X)[SFinite ρ]
 (h:X→K→SU2)(meas:∀i,Measurable (fun x=>h x i))
def based (x:X)(V:K→SU2):K→SU2:=fun i=>h x i*V i*(h x i)⁻¹
theorem frozen (x:X):MeasurePreserving (based h x) (graphHaar K) (graphHaar K):=
 measurePreserving_pi _ _ (fun i=>edge_gauge_haar (h x i) (h x i))
theorem with_tree:MeasurePreserving
 (fun p:X×(K→SU2)=>(p.1,based h p.1 p.2))
 (ρ.prod (graphHaar K)) (ρ.prod (graphHaar K)):=by
 apply (MeasurePreserving.id ρ).skew_product (g:=based h)
 · apply Measurable.of_eval;intro i
   exact (((meas i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)).mul
     ((meas i).comp measurable_fst).inv
 · exact Filter.Eventually.of_forall fun x=>(frozen h x).map_eq
theorem transfer {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(joint:Ω→X×(K→SU2))
 (reads:MeasurePreserving joint μ (ρ.prod (graphHaar K))):
 MeasurePreserving (fun a=>( (joint a).1,based h (joint a).1 (joint a).2))
 μ (ρ.prod (graphHaar K)):=(with_tree ρ h meas).comp reads
end LQG.Kinematics.Graph.RootedPetals
