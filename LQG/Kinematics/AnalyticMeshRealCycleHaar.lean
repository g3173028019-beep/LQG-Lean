import LQG.Kinematics.AnalyticMeshGeometricCycleShear
import LQG.Kinematics.AnalyticMeshRealWilsonComponents
import LQG.Kinematics.AnalyticMeshRealFrickeHaar
import Mathlib.Probability.Independence.Basic
/-! Pinned matrix-valued transfer of the actual closed-walk shear.
The untouched graph is retained in the output. Thus independent cycle
Haar is a conditional law even for circuits whose root paths have long
common segments, not merely a result for a bouquet with disjoint loops. -/
noncomputable section
namespace LQG.Kinematics.Graph.SelectedCycles
open MeasureTheory Function
open ComponentWilson (matrixPath path_code path_cont)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul)
open GeneralAnalyticAL (quat_injective quat_one)
attribute [local instance] Classical.propDecidable Classical.decEq
variable {V E K:Type} (G:Graph V E)(T:PetalOrientation.Graph.Routes (ComponentWilson.graph G) K)(sel:E→Prop)
abbrev Outside:= {e:E//¬sel e}
abbrev Active:= {e:E//sel e}
def join (x:Outside sel→SU2)(y:Active sel→SU2)(e:E):SU2:=if h:sel e then y ⟨e,h⟩ else x ⟨e,h⟩
theorem join_cont:Continuous (fun p:(Outside sel→SU2)×(Active sel→SU2)=>join sel p.1 p.2):=by
 apply continuous_pi;intro e;by_cases b:sel e
 · simpa only [join,dif_pos b] using (continuous_apply (⟨e,b⟩:Active sel)).comp continuous_snd
 · simpa only [join,dif_neg b] using (continuous_apply (⟨e,b⟩:Outside sel)).comp continuous_fst
def arm (x:Outside sel→SU2)(v:V):SU2:=matrixPath G (T.path v) (join sel x (fun _=>1))
def measured (x:Outside sel→SU2)(y:Active sel→SU2)(e:Active sel):SU2:=matrixPath G (T.closed e.val) (join sel x y)
theorem codes (x:Outside sel→SU2)(y:Active sel→SU2):
 quaternion∘join sel x y=PetalOrientation.Graph.Routes.bankOf sel (quaternion∘x) (quaternion∘y):=by
 funext e;by_cases h:sel e <;> simp [join,PetalOrientation.Graph.Routes.bankOf,h]
theorem arm_code (x:Outside sel→SU2)(v:V):quaternion (arm G T sel x v)=T.arm sel (quaternion∘x) v:=by
 rw [arm,path_code,codes];simp [Function.comp_def,quat_one,PetalOrientation.Graph.Routes.arm,PetalOrientation.Graph.Routes.frame]
theorem at_matrix (valid:T.avoids sel)(x:Outside sel→SU2)(y:Active sel→SU2)(e:Active sel):
 measured G T sel x y e=arm G T sel x (G.source e.val)*y e*(arm G T sel x (G.target e.val))⁻¹:=by
 apply quat_injective;unfold measured;rw [path_code,codes,spin_mul,spin_mul,quaternion_inv,arm_code,arm_code]
 exact T.shear sel valid _ _ e
variable [Fintype E]
theorem product_law (valid:T.avoids sel):MeasurePreserving (fun p:(Outside sel→SU2)×(Active sel→SU2)=>(p.1,measured G T sel p.1 p.2))
 ((graphHaar (Outside sel)).prod (graphHaar (Active sel))) ((graphHaar (Outside sel)).prod (graphHaar (Active sel))):=by
 apply (MeasurePreserving.id (graphHaar (Outside sel))).skew_product
 · apply measurable_pi_iff.mpr;intro e;exact ((path_cont G (T.closed e.val)).comp (join_cont sel)).measurable
 · apply Filter.Eventually.of_forall;intro x
   have hm (e:Active sel):MeasurePreserving (fun q:SU2=>arm G T sel x (G.source e.val)*q*(arm G T sel x (G.target e.val))⁻¹) H H:=
     (measurePreserving_mul_right H _).comp (measurePreserving_mul_left H _)
   rw [show measured G T sel x=(fun y e=>arm G T sel x (G.source e.val)*y e*(arm G T sel x (G.target e.val))⁻¹) from funext (fun y=>funext (at_matrix G T sel valid x y))];exact (measurePreserving_pi (fun _:Active sel=>H) (fun _=>H) hm).map_eq
theorem actual_law (valid:T.avoids sel):MeasurePreserving
 (fun a:E→SU2=>(fun e:Outside sel=>a e.val,fun e:Active sel=>matrixPath G (T.closed e.val) a))
 (graphHaar E) ((graphHaar (Outside sel)).prod (graphHaar (Active sel))):=by
 have split:=measurePreserving_piEquivPiSubtypeProd (fun _:E=>H) (fun e=>¬sel e)
 let ψ:=(fun a:E→SU2=>(fun e:Outside sel=>a e.val,fun e:Active sel=>a e.val))
 have sp:MeasurePreserving ψ (graphHaar E) ((graphHaar (Outside sel)).prod (graphHaar (Active sel))):=by
   let θ:{e:E//¬¬sel e}≃Active sel:={toFun:=fun i=>⟨i.val,Classical.not_not.mp i.property⟩,invFun:=fun i=>⟨i.val,not_not.mpr i.property⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
   exact ((MeasurePreserving.id _).prod (measurePreserving_piCongrLeft (fun _:{e:E//¬¬sel e}=>H) θ)).comp split
 have eq:(fun p:(Outside sel→SU2)×(Active sel→SU2)=>(p.1,measured G T sel p.1 p.2))∘ψ=
     (fun a=>(fun e:Outside sel=>a e.val,fun e:Active sel=>matrixPath G (T.closed e.val) a)):=by
    funext a;apply Prod.ext rfl;funext e;apply congrArg (matrixPath G (T.closed e.val));funext i;by_cases h:sel i <;> simp [ψ,join,h]
 rw [←eq];exact (product_law G T sel valid).comp sp
#print axioms product_law
#print axioms actual_law
end LQG.Kinematics.Graph.SelectedCycles
