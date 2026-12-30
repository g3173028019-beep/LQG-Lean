import LQG.Kinematics.AnalyticMeshOpenFaceGrid
import LQG.Kinematics.AnalyticMeshFiniteChartBasis
/-! The complete square cellulation is actually embeddable by affine
regular arcs. No false product measure for coincident or overlapping
links: different real grid edges can meet only at an endpoint. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.Grid
open Lean.Grind Polymer.Tetra
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def level (h:R):Nat→R | 0=>0 | n+1=>level h n+h
def interp (h:R)(i:Nat)(t:R):R:=level h i+h*t
theorem mono (h:R)(pos:0<h){i j:Nat}(le:i≤j):level h i≤level h j:=by
 induction j generalizing i with
 | zero=>have eq:i=0:=by omega
         subst i;exact Std.le_refl _
 | succ j ih=>
   by_cases eq:i=j+1
   · subst i;exact Std.le_refl _
   · have le':i≤j:=by omega
     have z:=ih le';change level h i≤level h j+h;grind
theorem gap (h:R)(pos:0<h){i j:Nat}(less:i<j):level h i+h≤level h j:=mono h pos less
theorem distinct (h:R)(pos:0<h){i j:Nat}(eq:level h i=level h j):i=j:=by
 by_cases lt:i<j
 · have g:=gap h pos lt;grind
 · by_cases opposite:j<i
   · have g:=gap h pos opposite;grind
   · omega
theorem range (h:R)(pos:0<h)(i:Nat){t:R}(seg:segment t):level h i≤interp h i t ∧ interp h i t≤level h i+h:=by
 have a:=OrderedRing.mul_nonneg (show 0≤h by grind) seg.1
 have b:=OrderedRing.mul_nonneg (show 0≤h by grind) (show 0≤1-t by obtain ⟨_,w⟩:=seg;grind)
 unfold interp;grind
theorem interior (h:R)(pos:0<h)(i:Nat){t:R}(a:0<t)(b:t<1):level h i<interp h i t ∧ interp h i t<level h i+h:=by
 have p:=OrderedRing.mul_pos pos a;have q:=OrderedRing.mul_pos pos (show 0<1-t by grind)
 unfold interp;grind
theorem off_nodes (h:R)(pos:0<h)(i j:Nat){t:R}(a:0<t)(b:t<1):interp h i t≠level h j:=by
 have ⟨l,u⟩:=interior h pos i a b
 by_cases lt:i<j
 · have g:=gap h pos lt;grind
 · have g:=mono h pos (show j≤i by omega);grind
theorem same (h:R)(pos:0<h)(i j:Nat){t u:R}(a:0<t)(b:t<1)(seg:segment u)(eq:interp h i t=interp h j u):i=j:=by
 have ⟨l,u'⟩:=interior h pos i a b;have ⟨lo,hi⟩:=range h pos j seg
 by_cases lt:i<j
 · have g:=gap h pos lt;grind
 · by_cases gt:j<i
   · have g:=gap h pos gt;grind
   · omega
def vertex {n:Nat}(h:R)(v:Vertices n):V R:=⟨level h v.1.val,level h v.2.val,0⟩
def path {n:Nat}(h:R):Edges n→R→V R
 | .inl (i,j),t=>⟨interp h i.val t,level h j.val,0⟩
 | .inr (i,j),t=>⟨level h i.val,interp h j.val t,0⟩
theorem starts {n:Nat}(h:R)(e:Edges n):path h e 0=vertex h ((primal n).s e):=by
 cases e with | inl p=>rcases p with ⟨i,j⟩;simp [path,vertex,primal,interp] <;> grind
              | inr p=>rcases p with ⟨i,j⟩;simp [path,vertex,primal,interp] <;> grind
theorem ends {n:Nat}(h:R)(e:Edges n):path h e 1=vertex h ((primal n).t e):=by
 cases e with | inl p=>rcases p with ⟨i,j⟩;apply V.ext <;> dsimp [path,vertex,primal,interp,level] <;> grind
              | inr p=>rcases p with ⟨i,j⟩;apply V.ext <;> dsimp [path,vertex,primal,interp,level] <;> grind
theorem embed {n:Nat}(h:R)(pos:0<h)(e:Edges n):embedding (path h e):=by
 intro t u _ _ eq;have c:=Field.mul_inv_cancel (a:=h) (by grind);have x:=congrArg V.x eq;have y:=congrArg V.y eq
 cases e with | inl p=>rcases p with ⟨i,j⟩;dsimp [path,interp] at x;grind
              | inr p=>rcases p with ⟨i,j⟩;dsimp [path,interp] at y;grind
theorem separated {n:Nat}(h:R)(pos:0<h){e d:Edges n}(ne:e≠d){t u:R}(st:segment t)(su:segment u)(eq:path h e t=path h d u):
 t=0 ∨ t=1:=by
 by_cases zero:t=0;exact .inl zero
 by_cases one:t=1;exact .inr one
 have a:0<t:=by obtain ⟨v,_⟩:=st;grind
 have b:t<1:=by obtain ⟨_,v⟩:=st;grind
 have x:=congrArg V.x eq;have y:=congrArg V.y eq
 cases e with
 | inl p=>obtain ⟨i,j⟩:=p;cases d with
            | inl q=>obtain ⟨k,l⟩:=q;exact False.elim (ne (congrArg Sum.inl (Prod.ext (Fin.ext (same h pos i.val k.val a b su x)) (Fin.ext (distinct h pos y)))))
            | inr q=>obtain ⟨k,l⟩:=q;exact False.elim (off_nodes h pos i.val k.val a b x)
 | inr p=>obtain ⟨i,j⟩:=p;cases d with
            | inl q=>obtain ⟨k,l⟩:=q;exact False.elim (off_nodes h pos j.val l.val a b y)
            | inr q=>obtain ⟨k,l⟩:=q;exact False.elim (ne (congrArg Sum.inr (Prod.ext (Fin.ext (distinct h pos x)) (Fin.ext (same h pos j.val l.val a b su y)))))
#print axioms embed
#print axioms separated
end LQG.Kinematics.AnalyticMesh.FaceElimination.Grid
