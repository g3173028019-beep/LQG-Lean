import LQG.Geometry.SurfaceAreaFusion
namespace LQG.Geometry.FusionAreaReach
open LQG.Geometry.SurfaceAreaFusion
variable {I:Type} [DecidableEq I]
def budget (x y:I→Nat):List I→Nat
 | []=>0 | a::l=>y a-x a+budget x y l
inductive Rise (g:(I→Nat)→Prop):(I→Nat)→(I→Nat)→Prop
 | stay (x):Rise g x x
 | up {x y} (r:I) (ok:g (liftAt x r)) (p:Rise g (liftAt x r) y):Rise g x y
private theorem drop (x y:I→Nat) (r:I) (hr:x r+2≤y r):∀L:List I,budget (liftAt x r) y L≤budget x y L ∧ (r∈L→budget (liftAt x r) y L<budget x y L):=by
 intro L;induction L with
 | nil=>simp [budget]
 | cons a l ih=>
   rcases ih with ⟨le,lt⟩;by_cases e:a=r
   · subst a;simp [budget,liftAt];constructor
     · omega
     · omega
   · have v:liftAt x r a=x a:=by simp [liftAt,e]
     simp only [budget,v];constructor
     · omega
     · intro h;have hm:r∈l:=by simpa [Ne.symm e] using h
       have z:=lt hm;omega
private theorem ascend (E:I→I→Prop) (d:I→I→Nat) (pos:∀i j,E i j→0<d i j) (L:List I) (cover:∀i,i∈L) (y:I→Nat) (gy:admissible E d y):∀n x,budget x y L=n→admissible E d x→(∀i,x i≤y i)→(∀i,x i%2=y i%2)→Rise (admissible E d) x y:=by
 intro n;induction n using Nat.strongRecOn with
 | _ n ih=>
   intro x bd gx dom par;by_cases eq:x=y
   · subst y;exact .stay x
   · have gap:∃i,x i<y i:=by
       apply Classical.byContradiction;intro no;apply eq;funext i;have di:=dom i
       by_cases z:x i<y i
       · exact False.elim (no ⟨i,z⟩)
       · omega
     rcases SurfaceAreaFusion.next E d x y gx gy pos par gap with ⟨r,hr,go⟩
     have le:∀i,liftAt x r i≤y i:=by intro i;by_cases h:i=r <;> simp [liftAt,h,hr,dom]
     have pa:∀i,liftAt x r i%2=y i%2:=by
       intro i;by_cases h:i=r
       · subst i;have z:=par r;simp [liftAt];omega
       · simpa [liftAt,h] using par i
     have dec:budget (liftAt x r) y L<n:=by have z:=(drop x y r hr L).2 (cover r);omega
     exact .up r go (ih _ dec _ rfl go le pa)
def joinP (x y:I→Nat) (i:I):Nat:=if x i≤y i then y i else x i
theorem connected (E:I→I→Prop) (d:I→I→Nat) (pos:∀i j,E i j→0<d i j) (L:List I) (cover:∀i,i∈L) (x y:I→Nat) (gx:admissible E d x) (gy:admissible E d y) (par:∀i,x i%2=y i%2):∃w,Rise (admissible E d) x w ∧ Rise (admissible E d) y w:=by
 let w:=joinP x y
 have good:admissible E d w:=by
   intro i j e;rcases gx i j e with ⟨a,b,c⟩;rcases gy i j e with ⟨u,v,z⟩;have pi:=par i;have pj:=par j
   by_cases hi:x i≤y i <;> by_cases hj:x j≤y j <;> simp [w,joinP,hi,hj] <;> omega
 have dx:∀i,x i≤w i:=by intro i;by_cases h:x i≤y i <;> simp [w,joinP,h]
 have dy:∀i,y i≤w i:=by intro i;by_cases h:x i≤y i <;> simp [w,joinP,h] <;> omega
 have px:∀i,x i%2=w i%2:=by intro i;by_cases h:x i≤y i <;> simp [w,joinP,h,par i]
 have py:∀i,y i%2=w i%2:=by intro i;by_cases h:x i≤y i <;> simp [w,joinP,h,par i]
 exact ⟨w,ascend E d pos L cover w good _ x rfl gx dx px,ascend E d pos L cover w good _ y rfl gy dy py⟩
#print axioms connected
end LQG.Geometry.FusionAreaReach
