import LQG.Kinematics.AnalyticMeshIndependentKeys
/-! Signed products of the *actual*, distinct fine SU(2) coordinates
are independent Haar coarse transports. Test-function formulation:
use normalized Haar, left invariance and inversion only on its own
admissible domain, never on arbitrary nonmeasurable subsets. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R S:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
structure HaarDomain (R S:Type) [Field R] where
 I:(Spin R→S)→S
 admissible:(Spin R→S)→Prop
 constant:∀s:S,I (fun _=>s)=s
 leftTests:∀f,admissible f→∀u:Spin R,admissible (fun x=>f (u*x))
 left:∀f,admissible f→∀u:Spin R,I (fun x=>f (u*x))=I f
 reverse:∀f,admissible f→I (fun x=>f x⁻¹)=I f
def signed (b:Bool)(u:Spin R):Spin R:=if b then u else u⁻¹
def integrateWord (M:HaarDomain R S):List Bool→Spin R→(Spin R→S)→S
 | [],pref,T=>T pref
 | b::bs,pref,T=>M.I (fun q=>integrateWord M bs (pref*signed b q) T)
theorem final_link (M:HaarDomain R S)(b:Bool)(u:Spin R)(T:Spin R→S)(ok:M.admissible T):
 M.I (fun q=>T (u*signed b q))=M.I T:=by
 cases b
 · exact (M.reverse (fun q=>T (u*q)) (M.leftTests T ok u)).trans (M.left T ok u)
 · exact M.left T ok u
theorem word_law (M:HaarDomain R S)(bs:List Bool)(non:bs≠[])(T:Spin R→S)(ok:M.admissible T):
 ∀u:Spin R,integrateWord M bs u T=M.I T:=by
 induction bs with
 | nil=>exact False.elim (non rfl)
 | cons b rest ih=>
   intro u;cases rest with
   | nil=>exact final_link M b u T ok
   | cons h t=>
     change M.I (fun q=>integrateWord M (h::t) (u*signed b q) T)=M.I T
     rw [show (fun q=>integrateWord M (h::t) (u*signed b q) T)=(fun _=>M.I T) from funext (fun q=>ih (by simp) _)]
     exact M.constant _
def fineJoint (M:HaarDomain R S):List (List Bool)→(List (Spin R)→S)→S
 | [],F=>F []
 | w::ws,F=>integrateWord M w 1 (fun g=>fineJoint M ws (fun z=>F (g::z)))
def coarseJoint (M:HaarDomain R S):Nat→(List (Spin R)→S)→S
 | 0,F=>F []
 | n+1,F=>M.I (fun g=>coarseJoint M n (fun z=>F (g::z)))
def legitimate (M:HaarDomain R S):Nat→(List (Spin R)→S)→Prop
 | 0,_=>True
 | n+1,F=>M.admissible (fun g=>coarseJoint M n (fun z=>F (g::z))) ∧ ∀g,legitimate M n (fun z=>F (g::z))
theorem aggregate (M:HaarDomain R S)(ws:List (List Bool))(occupied:∀w∈ws,w≠[])(F:List (Spin R)→S)
 (valid:legitimate M ws.length F):fineJoint M ws F=coarseJoint M ws.length F:=by
 induction ws generalizing F with
 | nil=>rfl
 | cons w ws ih=>
   have rest:∀w∈ws,w≠[]:=fun w k=>occupied w (List.mem_cons.mpr (.inr k))
   have e:(fun g=>fineJoint M ws (fun z=>F (g::z)))=(fun g=>coarseJoint M ws.length (fun z=>F (g::z))):=
     funext (fun g=>ih rest _ (valid.2 g))
   rw [fineJoint,e];exact word_law M w (occupied _ List.mem_cons_self) _ valid.1 1
structure SamplePath (R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] (m:List (V R)) where
 f:R→V R
 injective:embedding f
 tree:Tree f m 0 1
def hands {m:List (V R)}(p:SamplePath R m):List Bool:=(leaves p.tree).map (fun a=>decide (before (p.f a.lo) (p.f a.hi)))
def fineKeys {m:List (V R)}(p:SamplePath R m):List (V R→Prop):=(leaves p.tree).map imageKey
theorem hands_nonempty {m:List (V R)}(p:SamplePath R m):hands p≠[]:=by
 obtain ⟨a,mem,_⟩:=covers p.tree 0 ⟨by grind,by grind⟩
 intro empty;have z:decide (before (p.f a.lo) (p.f a.hi))∈hands p:=List.mem_map.mpr ⟨a,mem,rfl⟩
 rw [empty] at z;exact List.not_mem_nil z
theorem distinct_family_keys {m:List (V R)}(ps:List (SamplePath R m))(indep:ps.Pairwise (fun p q=>coarseApart p.f q.f)):
 (ps.flatMap fineKeys).Nodup:=by
 induction ps with
 | nil=>simp
 | cons p ps ih=>
   obtain ⟨different,others⟩:=List.pairwise_cons.mp indep
   simp only [List.flatMap_cons,List.nodup_append]
   refine ⟨distinct_tree_keys p.injective p.tree,ih others,?_⟩
   intro x mx y my e
   obtain ⟨a,_,rfl⟩:=List.mem_map.mp mx
   obtain ⟨q,mq,yq⟩:=List.mem_flatMap.mp my;obtain ⟨b,_,rfl⟩:=List.mem_map.mp yq
   exact disjoint_curve_keys (different q mq) a b e
theorem geometry_haar (M:HaarDomain R S){m:List (V R)}(ps:List (SamplePath R m))
 (indep:ps.Pairwise (fun p q=>coarseApart p.f q.f))(F:List (Spin R)→S)(valid:legitimate M ps.length F):
 (ps.flatMap fineKeys).Nodup ∧ fineJoint M (ps.map hands) F=coarseJoint M ps.length F:=by
 refine ⟨distinct_family_keys ps indep,?_⟩
 have ok:∀w∈ps.map hands,w≠[]:=by intro w h;obtain ⟨p,_,rfl⟩:=List.mem_map.mp h;exact hands_nonempty p
 simpa only [List.length_map] using aggregate M (ps.map hands) ok F (by simpa using valid)
#print axioms geometry_haar
end LQG.Kinematics.AnalyticMesh
