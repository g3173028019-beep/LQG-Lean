import LQG.Kinematics.AnalyticMeshFaceEmbeddedBoundary
/-! Every square of an arbitrary n×n open rectangular subdivision is a
literal based closed walk, not a formal independent plaquette label.
The four sides and the two real incident faces determine a dual path
from the exterior along each column, including the last row/column. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.Grid
open LQG.Kinematics.PetalOrientation (Graph)
abbrev Faces (n:Nat):=Fin n×Fin n
abbrev Vertices (n:Nat):=Fin (n+1)×Fin (n+1)
abbrev Edges (n:Nat):=(Fin n×Fin (n+1))⊕(Fin (n+1)×Fin n)
def primal (n:Nat):Graph (Vertices n) (Edges n) where
 s | .inl (i,j)=>(i.castSucc,j) | .inr (i,j)=>(i,j.castSucc)
 t | .inl (i,j)=>(i.succ,j) | .inr (i,j)=>(i,j.succ)
def lower {n:Nat}(j:Fin (n+1)):Option (Fin n):=if h:0<j.val then some ⟨j.val-1,by omega⟩ else none
def upper {n:Nat}(j:Fin (n+1)):Option (Fin n):=if h:j.val<n then some ⟨j.val,h⟩ else none
def dual (n:Nat):Graph (Option (Faces n)) (Edges n) where
 s | .inl (i,j)=>(lower j).map (fun v=>(i,v)) | .inr (i,j)=>(lower i).map (fun v=>(v,j))
 t | .inl (i,j)=>(upper j).map (fun v=>(i,v)) | .inr (i,j)=>(upper i).map (fun v=>(v,j))
theorem lower_eq {n:Nat}(j:Fin (n+1))(k:Fin n):lower j=some k ↔ j=k.succ:=by
 unfold lower;split
 · rename_i h;constructor
   · intro e;have v:=congrArg Fin.val (Option.some.inj e);apply Fin.ext;dsimp at v ⊢;omega
   · intro e;subst j;rfl
 · rename_i h;constructor
   · intro e;cases e
   · intro e;subst j;exact False.elim (h (Nat.zero_lt_succ _))
theorem upper_eq {n:Nat}(j:Fin (n+1))(k:Fin n):upper j=some k ↔ j=k.castSucc:=by
 unfold upper;split
 · rename_i h;constructor
   · intro e;have d:=Option.some.inj e;exact Fin.ext (congrArg (fun a:Fin n=>a.val) d)
   · intro e;subst j;rfl
 · rename_i h;constructor
   · intro e;cases e
   · intro e;subst j;exact False.elim (h k.isLt)
theorem rowMap {n:Nat}(p:Option (Fin n))(i k j:Fin n):p.map (fun t=>(i,t))=some (k,j) ↔ i=k ∧ p=some j:=by cases p <;> simp
theorem colMap {n:Nat}(p:Option (Fin n))(j i k:Fin n):p.map (fun t=>(t,j))=some (i,k) ↔ p=some i ∧ j=k:=by cases p <;> simp
def base {n:Nat}(f:Faces n):Vertices n:=(f.1.castSucc,f.2.castSucc)
def H {n:Nat}(i:Fin n)(j:Fin (n+1)):Edges n:=.inl (i,j)
def Vt {n:Nat}(i:Fin (n+1))(j:Fin n):Edges n:=.inr (i,j)
def face {n:Nat}(f:Faces n):(primal n).Walk (base f) (base f):=
 .backward (Vt f.1.castSucc f.2) (.backward (H f.1 f.2.succ)
   (.forward (Vt f.1.succ f.2) (.forward (H f.1 f.2.castSucc) (.nil (base f)))))
theorem actualEdges {n:Nat}(f:Faces n):(steps (face f)).map Prod.fst=
 [.inl (f.1,f.2.castSucc),.inr (f.1.succ,f.2),.inl (f.1,f.2.succ),.inr (f.1.castSucc,f.2)]:=rfl
theorem occurrence {n:Nat}(f:Faces n)(e:Edges n):e∈(steps (face f)).map Prod.fst ↔ (dual n).s e=some f ∨ (dual n).t e=some f:=by
 obtain ⟨i,j⟩:=f;rw [actualEdges];cases e with
 | inl ij=>obtain ⟨k,m⟩:=ij;simp [dual,rowMap,lower_eq,upper_eq];grind
 | inr ij=>obtain ⟨m,k⟩:=ij;simp [dual,colMap,lower_eq,upper_eq];grind
theorem simple {n:Nat}(f:Faces n):((steps (face f)).map Prod.fst).Nodup:=by
 obtain ⟨i,j⟩:=f
 have ne (k:Fin n):k.castSucc≠k.succ:=by intro q;have v:=congrArg Fin.val q;dsimp at v;omega
 rw [actualEdges];simp [ne,Ne.symm (ne i)]
theorem column {n:Nat}(i:Fin n)(k:Nat):∀hk:k<n,Nonempty ((dual n).Walk none (some (i,⟨k,hk⟩))) :=by
 induction k with
 | zero=>
   intro hk;let e:Edges n:=.inl (i,⟨0,by omega⟩)
   have s:(dual n).s e=none:=by simp [e,dual,lower]
   have t:(dual n).t e=some (i,⟨0,hk⟩):=by simp [e,dual,upper,hk]
   rw [←t];exact ⟨.forward e (by rw [s];exact .nil none)⟩
 | succ k ih=>
   intro hk
   have h:k<n:=by omega
   let e:Edges n:=.inl (i,⟨k+1,by omega⟩)
   have s:(dual n).s e=some (i,⟨k,h⟩):=by simp [e,dual,lower]
   have t:(dual n).t e=some (i,⟨k+1,hk⟩):=by simp [e,dual,upper,hk]
   obtain ⟨p⟩:=ih h
   rw [←t];exact ⟨.forward e (by rw [s];exact p)⟩
def sheet (n:Nat):Surface (Vertices n) (Edges n) (Faces n):=
 ⟨primal n,base,face,dual n,occurrence,simple,fun f=>column f.1 f.2.val f.2.isLt⟩
#print axioms sheet
end LQG.Kinematics.AnalyticMesh.FaceElimination.Grid
