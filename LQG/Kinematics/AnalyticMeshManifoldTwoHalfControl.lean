import LQG.Kinematics.AnalyticMeshManifoldWeylTrain
/-! Full *independent* action on two physical subholonomies at the same
regular crossing. No auxiliary Gauss transform of the new bivalent
node is assumed: it is itself reproduced by a finite Weyl pulse train
on this graph. Other complete physical links are unchanged. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
theorem realize_word {T:(P→Spin R)→Prop}(p:P)(rich:∀k:Spin R,∃K,T K ∧ K p=k)(ks:List (Spin R)):
 ∃fs:List (P→Spin R),(∀f∈fs,T f) ∧ amplitudes p fs=ks:=by
 induction ks with
 | nil=>exact ⟨[],by simp,rfl⟩
 | cons k ks ih=>
   obtain ⟨g,yes,atP⟩:=rich k;obtain ⟨gs,all,eq⟩:=ih
   exact ⟨g::gs,by intro f hf;rcases List.mem_cons.mp hf with rfl|mem;exact yes;exact all f mem,
     by change g p::amplitudes p gs=k::ks;rw [atP,eq]⟩
theorem realize_halves (complete:orderComplete R)(d:Disk a t)(T:Smearings d)(ks:List (Spin R)):
 ∃fs:List (P→Spin R),fs.length=2*ks.length ∧ (∀f∈fs,T.allowed f) ∧ 
   incoming (amplitudes (a.edge.path t) fs)=incoming ks ∧ outgoing (amplitudes (a.edge.path t) fs)=outgoing ks:=by
 induction ks with
 | nil=>exact ⟨[],rfl,by simp,rfl,rfl⟩
 | cons k ks ih=>
   obtain ⟨s,sq,pos⟩:=spin_half complete k;obtain ⟨f,ok,val⟩:=T.amplitude s pos
   obtain ⟨fs,len,all,left,right⟩:=ih
   refine ⟨f::f::fs,by simp only [List.length_cons];omega,?_,?_,?_⟩
   · intro g h;rcases List.mem_cons.mp h with rfl|m;exact ok
     rcases List.mem_cons.mp m with rfl|m;exact ok;exact all g m
   · change f _*(f _*incoming (amplitudes _ fs))=k*incoming ks
     rw [val,left,←assoc,sq]
   · change outgoing (amplitudes _ fs)*f _*f _=outgoing ks*k
     rw [val,right,assoc,sq]
def Independent (d:Disk a t)(G:PuncturedGraph a t)(l r:Spin R)(fs:List (P→Spin R)):Prop:=
 ∀W:Oriented P R,let Z:=d.train G fs W
 Z.transport G.left=W.transport G.left*l ∧ Z.transport G.right=r*W.transport G.right ∧
 ∀b∈basisOf D,b.key≠a.key→G.read Z b=G.read W b
theorem four_admitted (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(T:(P→Spin R)→Prop)
 (full:∀k,∃K,T K ∧ K (a.edge.path t)=k)(l r:Spin R):
 ∃fs:List (P→Spin R),fs.length=4 ∧ (∀f∈fs,T f) ∧ Independent d G l r fs:=by
 obtain ⟨ks,len,ls,rs⟩:=four_turns complete l r
 obtain ⟨fs,all,amp⟩:=realize_word _ full ks
 refine ⟨fs,?_,all,?_⟩
 · have h:=congrArg List.length amp;simpa only [amplitudes,List.length_map,len] using h
 · intro W;simpa only [amp,ls,rs] using d.half_train complete ops G inside fs W
theorem four_or_eight (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(T:Smearings d)(l r:Spin R):
 ∃fs:List (P→Spin R),fs.length=8 ∧ (∀f∈fs,T.allowed f) ∧ Independent d G l r fs:=by
 obtain ⟨ks,len,ls,rs⟩:=four_turns complete l r
 obtain ⟨fs,num,all,sameL,sameR⟩:=realize_halves complete d T ks
 refine ⟨fs,by omega,all,?_⟩
 intro W;simpa only [sameL,sameR,ls,rs] using d.half_train complete ops G inside fs W
#print axioms four_admitted
#print axioms four_or_eight
end LQG.Kinematics.AnalyticMesh.AtlasGeom

