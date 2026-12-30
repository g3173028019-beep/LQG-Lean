import LQG.Kinematics.AnalyticMeshManifoldTwoHalfControl
/-! A single physical local flux family already forces the two
split holonomies to be independent Haar, jointly with all untouched
observations. The new bivalent-node Gauss law is not an additional
hypothesis in SU(2). An abelian group has no corresponding commutator
control. Fubini/admissible test hypotheses are stated, not hidden. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P V B:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
abbrev LabState (P R B:Type)[Field R]:=Oriented P R×B
def stepTest (d:Disk a t)(G:PuncturedGraph a t)(K:P→Spin R)(F:LabState P R B→V)(z:LabState P R B):V:=F (d.acted K G.fine z.1,z.2)
def trainTest (d:Disk a t)(G:PuncturedGraph a t)(fs:List (P→Spin R))(F:LabState P R B→V)(z:LabState P R B):V:=
 F (d.train G fs z.1,z.2)
structure TestedLaw (d:Disk a t)(G:PuncturedGraph a t)(T:Smearings d)(E:(LabState P R B→V)→V) where
 test:(LabState P R B→V)→Prop
 stable:∀K,T.allowed K→∀F,test F→test (stepTest d G K F) ∧ E (stepTest d G K F)=E F
theorem TestedLaw.full_train {d:Disk a t}{G:PuncturedGraph a t}{T:Smearings d}{E:(LabState P R B→V)→V}
 (L:TestedLaw d G T E)(fs:List (P→Spin R))(ok:∀f∈fs,T.allowed f)(F:LabState P R B→V)(test:L.test F):
 L.test (trainTest d G fs F) ∧ E (trainTest d G fs F)=E F:=by
 induction fs with
 | nil=>have eq:trainTest d G [] F=F:=by funext z;rcases z with ⟨w,b⟩;rfl
        rw [eq];exact ⟨test,rfl⟩
 | cons f fs ih=>
   obtain ⟨tail,eq⟩:=ih (fun k m=>ok k (List.mem_cons_of_mem _ m))
   obtain ⟨new,j⟩:=L.stable _ (ok f List.mem_cons_self) _ tail
   exact ⟨new,j.trans eq⟩
theorem split_Haar (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(T:Smearings d)(E:(LabState P R B→V)→V)(L:TestedLaw d G T E)
 (M:TestHaar R V)(cs:List (Cell D))(clear:∀c∈cs,c∈basisOf D ∧ c.key≠a.key)
 (F:Spin R→Spin R→List (Spin R)→B→V)
 (tested:L.test (fun z=>F (z.1.transport G.left) (z.1.transport G.right) (G.rest z.1 cs) z.2))
 (slice:∀(z:LabState P R B) x,M.admissible (fun b=>F x b (G.rest z.1 cs) z.2))
 (outer:∀z:LabState P R B,M.admissible (fun a=>M.I (fun b=>F a b (G.rest z.1 cs) z.2)))
 (fubini:M.I (fun l=>M.I (fun r=>E (fun z=>F (z.1.transport G.left*l) (r*z.1.transport G.right) (G.rest z.1 cs) z.2)))=
 E (fun z=>M.I (fun l=>M.I (fun r=>F (z.1.transport G.left*l) (r*z.1.transport G.right) (G.rest z.1 cs) z.2)))):
 E (fun z=>F (z.1.transport G.left) (z.1.transport G.right) (G.rest z.1 cs) z.2)=
 E (fun z=>M.I (fun x=>M.I (fun y=>F x y (G.rest z.1 cs) z.2))):=by
 let raw:=fun z:LabState P R B=>F (z.1.transport G.left) (z.1.transport G.right) (G.rest z.1 cs) z.2
 let shifted:=fun l r (z:LabState P R B)=>F (z.1.transport G.left*l) (r*z.1.transport G.right) (G.rest z.1 cs) z.2
 have same (l r:Spin R):E (shifted l r)=E raw:=by
   obtain ⟨fs,_,all,g⟩:=four_or_eight complete ops d G inside T l r
   have eq:trainTest d G fs raw=shifted l r:=by
     funext z;obtain ⟨i,j,rest⟩:=g z.1
     have quiet:G.rest (d.train G fs z.1) cs=G.rest z.1 cs:=list_equal_on _ _ _ (fun c m=>rest c (clear c m).1 (clear c m).2)
     dsimp only [trainTest,raw,shifted];rw [i,j,quiet]
   exact (congrArg E eq).symm.trans (L.full_train fs all raw tested).2
 have onEach(z:LabState P R B):
   (M.I (fun l=>M.I (fun r=>shifted l r z)))=M.I (fun x=>M.I (fun y=>F x y (G.rest z.1 cs) z.2)):=by
   let J:=fun x=>M.I (fun y=>F x y (G.rest z.1 cs) z.2)
   have part (x:Spin R):M.I (fun r=>shifted x r z)=J (z.1.transport G.left*x):=
      (M.rightShift _ (slice z _) (z.1.transport G.right)).2
   exact (congrArg M.I (funext part)).trans (M.left J (outer z) (z.1.transport G.left))
 calc
  E raw=M.I (fun _=>M.I (fun _=>E raw)):=by rw [M.constant,M.constant]
  _=M.I (fun l=>M.I (fun r=>E (shifted l r))):=by
    apply congrArg M.I;funext l;apply congrArg M.I;funext r;exact (same l r).symm
  _=E (fun z=>M.I (fun l=>M.I (fun r=>shifted l r z))):=fubini
  _=_:=congrArg E (funext onEach)
#print axioms split_Haar
end LQG.Kinematics.AnalyticMesh.AtlasGeom

