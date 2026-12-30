import LQG.Kinematics.AnalyticMeshFaceTreeCoordinates
/-! The shelling theorem for actual based closed walks of a spatial graph.
A gauge change at every graph vertex conjugates each measured face at its
own base, including on shared links. Incidence is imposed on the graph
walk itself rather than an independently asserted word of observables. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Graph Spin)
variable {E F V R:Type}[Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def steps {Γ:Graph V E}{i j:V}:Γ.Walk i j→SignedWord E
 | .nil _=>[] | .forward e p=>steps p++[(e,true)] | .backward e p=>steps p++[(e,false)]
theorem walked {Γ:Graph V E}{i j:V}(p:Γ.Walk i j)(a:E→Spin R):evalWord a (steps p)=p.val a:=by
 induction p with
 | nil=>rfl
 | forward e p ih=>
   change foldWord _ (_++[(e,true)])=_;rw [fold_join]
   change evalWord a (steps p)*(a e*1)=_;rw [ih,unitR];rfl
 | backward e p ih=>
   change foldWord _ (_++[(e,false)])=_;rw [fold_join]
   change evalWord a (steps p)*((a e)⁻¹*1)=_;rw [ih,unitR];rfl
structure Surface (V E F:Type) where
 primary:Graph V E
 base:F→V
 perimeter:∀f,primary.Walk (base f) (base f)
 dual:Graph (Option F) E
 occurrence:∀f e,e∈(steps (perimeter f)).map Prod.fst ↔ dual.s e=some f ∨ dual.t e=some f
 simple:∀f,((steps (perimeter f)).map Prod.fst).Nodup
 reach:∀f,Nonempty (dual.Walk none (some f))
def Surface.sheet (S:Surface V E F):Sheet E F:=⟨S.dual,fun f=>steps (S.perimeter f),S.occurrence,S.simple,S.reach⟩
theorem Surface.circuits (S:Surface V E F)(xs:List F)(nd:xs.Nodup):
 ∃p:List (Cut E F),Valid S.sheet xs p ∧ ∀(target:F→Spin R)(external:E→Spin R),
 ∃a:E→Spin R,(∀f∈xs,(S.perimeter f).val a=target f) ∧ (∀e,(∀c∈p,e≠c.pivot)→a e=external e):=by
 obtain ⟨p,v⟩:=S.sheet.plan xs nd
 refine ⟨p,v,?_⟩;intro t b;obtain ⟨a,obs,out⟩:=v.realizes t b
 exact ⟨a,fun f h=>(walked (S.perimeter f) a).symm.trans (obs f h),out⟩
theorem Surface.trace_invariant (S:Surface V E F)(g:V→Spin R)(a:E→Spin R)(f:F):
 ((S.perimeter f).val (S.primary.gauge g a)).val.tr=((S.perimeter f).val a).val.tr:=by
 rw [Graph.Walk.covariance]
 exact LQG.Kinematics.PetalOrientation.Q.tr_conjugate _ _ (g (S.base f)).property
#print axioms Surface.circuits
#print axioms Surface.trace_invariant
end LQG.Kinematics.AnalyticMesh.FaceElimination
