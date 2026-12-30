import Std
/-! Each ordered triple contributes once, not three times, when all
oriented pair rows are added: its three pair incidences have signs +,-,+. -/
namespace LQG.Geometry.OrientedTripleIncidence
open Lean.Grind Std
variable {X R:Type} [CommRing R]
def S : List X→(X→R)→R | [],_=>0 | a::v,f=>f a+S v f
def pairs : List X→(X→X→R)→R | [],_=>0 | a::v,f=>S v (f a)+pairs v f
def triples : List X→(X→X→X→R)→R | [],_=>0 | a::v,q=>pairs v (q a)+triples v q
theorem plus (l:List X) (f g:X→R):S l (fun x=>f x+g x)=S l f+S l g:=by
 induction l with
 | nil=>simp only [S];grind
 | cons a l ih=>simp only [S,ih];grind
theorem neg (l:List X) (f:X→R):S l (fun x=> -f x)= -S l f:=by
 induction l with
 | nil=>simp only [S];grind
 | cons a l ih=>simp only [S,ih];grind
theorem same (l:List X) (f g:X→R) (h:∀a,a∈l→f a=g a):S l f=S l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp only [S,h a (.head _),ih (fun i hi=>h i (.tail _ hi))]
theorem zeros (l:List X) (f:X→R) (h:∀a,a∈l→f a=0):S l f=0:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [S,h a (.head _),ih (fun i hi=>h i (.tail _ hi))];grind
theorem pair_plus (l:List X) (f g:X→X→R):
 pairs l (fun a b=>f a b+g a b)=pairs l f+pairs l g:=by
 induction l with
 | nil=>simp only [pairs];grind
 | cons a l ih=>simp only [pairs,plus,ih];grind
theorem pair_same (l:List X) (f g:X→X→R) (h:∀a b,a∈l→b∈l→f a b=g a b):pairs l f=pairs l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [pairs,pairs,same l (f a) (g a) (fun b hb=>h a b (.head _) (.tail _ hb)),ih (fun x y hx hy=>h x y (.tail _ hx) (.tail _ hy))]

theorem anti (l:List X) (f:X→X→R) (d:∀a,f a a=0) (s:∀a b,f a b= -f b a):
 S l (fun a=>S l (f a))=0:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have E:S l (fun b=>f b a)= -S l (f a):=(same l _ _ (fun b _=>s b a)).trans (neg l (f a))
   simp only [S,plus,d,E,ih];grind

theorem incidence (l:List X) (q:X→X→X→R) (rep1:∀a b,q a b a=0)
 (rep2:∀a b,q a b b=0) (swap:∀a b c,q a b c= -q a c b) (cycle:∀a b c,q a b c=q c a b):
 pairs l (fun a b=>S l (q a b))=triples l q:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have side:=anti l (q a) (rep2 a) (swap a)
   have Z:=zeros l (fun b=>q a b a) (fun b _=>rep1 a b)
   have P:=pair_same l (fun x y=>q x y a) (q a) (fun x y _ _=>cycle x y a)
   simp only [pairs,S,plus,pair_plus,triples,ih,side,Z,P];grind

theorem picker [DecidableEq X] (l:List X) (ok:l.Nodup) (x:X) (r:R):
 S l (fun k=>if k=x then r else 0)=(if x∈l then r else 0):=by
 induction l with
 | nil=>simp [S]
 | cons a l ih=>
   have H:=List.nodup_cons.mp ok;rw [S,ih H.2]
   by_cases E:a=x
   · subst a;simp [H.1];grind
   · have ne:x≠a:=Ne.symm E;simp [E,ne];split <;> grind

#print axioms incidence
end LQG.Geometry.OrientedTripleIncidence
