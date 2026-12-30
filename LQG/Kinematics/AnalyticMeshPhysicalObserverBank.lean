import LQG.Kinematics.AnalyticMeshCoarseObserverShell
/-! Restrict an honest shell on a lattice edge universe to a single
finite physical bank. Arbitrary default labels outside the bank never
enter either the pivots or the spectators. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {E F K R:Type}
def renameWord (tag:E→K)(w:SignedWord E):SignedWord K:=w.map (fun p=>(tag p.1,p.2))
def Cut.rename (tag:E→K)(c:Cut E F):Cut K F:=⟨c.face,tag c.pivot,c.forward,renameWord tag c.before,renameWord tag c.after⟩
def contained (P:E→Prop)(w:SignedWord E):Prop:=∀e∈w.map Prod.fst,P e
theorem renameKeys (tag:E→K)(w:SignedWord E):
 (renameWord tag w).map Prod.fst=(w.map Prod.fst).map tag:=by simp [renameWord,List.map_map,Function.comp_def]
theorem Cut.rename_boundary (tag:E→K)(c:Cut E F):(c.rename tag).boundary=renameWord tag c.boundary:=by
 simp [Cut.rename,renameWord,Cut.boundary]
theorem contained_parts (P:E→Prop)(c:Cut E F)(sup:contained P c.boundary):
 contained P c.before ∧ P c.pivot ∧ contained P c.after:=by
 simp only [contained,Cut.boundary,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at sup
 exact ⟨fun e h=>sup e (.inl h),sup c.pivot (.inr (.inl rfl)),fun e h=>sup e (.inr (.inr h))⟩
theorem rename_lacks {P:E→Prop}{tag:E→K}{loc:K→E}(on:∀e,P e→loc (tag e)=e)
 {e:E}{w:SignedWord E}(h:lacks e w)(inE:P e)(inW:contained P w):lacks (tag e) (renameWord tag w):=by
 intro occurs;rw [renameKeys] at occurs;obtain ⟨a,ha,eq⟩:=List.mem_map.mp occurs
 have same:a=e:=((on a (inW a ha)).symm.trans (congrArg loc eq)).trans (on e inE)
 exact h (same ▸ ha)
theorem rename_shell {P:E→Prop}{tag:E→K}{loc:K→E}(on:∀e,P e→loc (tag e)=e)
 (p:List (Cut E F))(ok:ShellOK p)(within:∀c∈p,contained P c.boundary):ShellOK (p.map (Cut.rename tag)):=by
 induction p with
 | nil=>trivial
 | cons s ps ih=>
   obtain ⟨lt,exactS,rt⟩:=contained_parts P s (within s List.mem_cons_self)
   refine ⟨⟨rename_lacks on ok.1.1 exactS lt,rename_lacks on ok.1.2 exactS rt⟩,?_,
    ih ok.2.2 (fun c mem=>within c (List.mem_cons_of_mem _ mem))⟩
   intro a mem;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp mem
   rw [Cut.rename_boundary];exact rename_lacks on (ok.2.1 _ hb) exactS (within b (List.mem_cons_of_mem _ hb))
variable [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem rename_eval (tag:E→K)(a:K→Spin R)(w:SignedWord E):
 evalWord a (renameWord tag w)=evalWord (a∘tag) w:=by
 induction w with
 | nil=>rfl
 | cons s t ih=>
   change signed s.2 (a (tag s.1))*evalWord a (renameWord tag t)=signed s.2 (a (tag s.1))*evalWord (a∘tag) t
   rw [ih]
#print axioms rename_shell
#print axioms rename_eval
end LQG.Kinematics.AnalyticMesh.FaceElimination
