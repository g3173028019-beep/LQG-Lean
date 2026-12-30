import Std
namespace LQG.Geometry.SurfaceAreaFusion
def coeff (s t:Int):Nat→Int | 0=>1 | 1=>s | _=>t
def word (s t:Int) (i j:Nat):Int:=coeff s t i*coeff s t j
theorem measured : (List.range 3).all (fun i=>(List.range 3).all (fun j=>word 1 1 i j+word (-1) (-1) i j-word 1 (-1) i j-word (-1) 1 i j == (if (i==1 && j==2) || (i==2 && j==1) then 4 else 0)))=true:=by decide
variable {I:Type} [DecidableEq I]
def admissible (E:I→I→Prop) (d:I→I→Nat) (x:I→Nat):Prop:=∀i j,E i j→x i≤x j+d i j ∧ d i j≤x i+x j ∧ (x i+x j+d i j)%2=0
def liftAt (x:I→Nat) (r i:I):Nat:=if i=r then x i+2 else x i
private theorem least (x:I→Nat) (p:I→Prop):∀n,(∃i,p i ∧ x i≤n)→∃i,p i ∧ ∀j,p j→x i≤x j:=by
 intro n;induction n with
 | zero=>rintro ⟨i,h,t⟩;exact ⟨i,h,fun j _=>by omega⟩
 | succ n ih=>
   intro h;by_cases b:∃i,p i ∧ x i≤n
   · exact ih b
   · rcases h with ⟨i,hi,v⟩;refine ⟨i,hi,?_⟩;intro j hj
     by_cases t:x j≤n
     · exact False.elim (b ⟨j,hj,t⟩)
     · omega
private theorem room (x z y w d:Nat) (g1:x≤z+d) (g2:y≤w+d) (p:0<d) (r:x+2≤y) (par:(x+z+d)%2=0) (small:z<w→x≤z):x+2≤z+d:=by
 by_cases s:z<w
 · have h:=small s;omega
 · omega
theorem next (E:I→I→Prop) (d:I→I→Nat) (x y:I→Nat) (gx:admissible E d x) (gy:admissible E d y) (pos:∀i j,E i j→0<d i j) (par:∀i,x i%2=y i%2) (gap:∃i,x i<y i):∃r,x r+2≤y r ∧ admissible E d (liftAt x r):=by
 rcases gap with ⟨k,hk⟩;rcases least x (fun i=>x i<y i) (x k) ⟨k,hk,Nat.le_refl _⟩ with ⟨r,z,small⟩
 have step:x r+2≤y r:=by have h:=par r;omega
 refine ⟨r,step,?_⟩;intro i j e
 rcases gx i j e with ⟨g,h,p⟩;rcases gy i j e with ⟨G,H,P⟩
 by_cases a:i=r
 · subst i;by_cases b:j=r
   · subst j;simp [liftAt];omega
   · have q:=room _ _ _ _ _ g G (pos r j e) step p (small j);simp [liftAt,b];omega
 · by_cases b:j=r
   · subst j;simp [liftAt,a];omega
   · simp [liftAt,a,b];omega
#print axioms measured
#print axioms next
end LQG.Geometry.SurfaceAreaFusion
