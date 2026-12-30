import LQG.Geometry.OrientedTripleIncidence
import LQG.Geometry.OrientedFluxContractions
/-! Entire Gauss node killed for cyclic ordered tangent chirotope:
every ordered (distinct) orientation is +. Neither the spins nor
the number of edges are restricted. -/
namespace LQG.Geometry.CyclicTangentWard
open Lean.Grind
open LQG.Geometry.NamedMagneticPauli
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.OrientedShapeCommutator
open LQG.Geometry.OrientedFluxContractions LQG.Geometry.OrientedTripleIncidence
variable {A X R:Type} [DecidableEq A] [DecidableEq X] [CommRing R]
def T (i:R) (v:X→List A) (f:Wf A R) (s:Config A) (x y z:X):=triple8 i (v x) (v y) (v z) f s
def red (q:X→X→X→R) (x y z:X):R:=if x=y ∨ y=z ∨ z=x then 0 else q x y z
theorem total (i:R) (v:X→List A) (l:List X) (f:Wf A R) (s:Config A) (x y:X):
 S l (T i v f s x y)=triple8 i (v x) (v y) (l.flatMap v) f s:=by
 induction l with
 | nil=>simp only [S,List.flatMap_nil,triple8,three,flux,flux_zero];grind
 | cons z l ih=>simp only [S,List.flatMap_cons,LQG.Geometry.GroupedMagneticOrientation.right,ih,T]
theorem offdiag (q:X→X→X→R) (x y k:X) (xy:x≠y):
 q x y k=red q x y k+(if k=x then q x y x else 0)+(if k=y then q x y y else 0):=by
 by_cases e:k=x
 · subst k;simp [red,xy];grind
 · by_cases t:k=y
   · subst k;simp [red,Ne.symm xy];grind
   · simp [red,xy,e,t,Ne.symm t];grind

theorem vanish_row (i:R) (ii:i*i= -1) (v:X→List A) (l:List X) (nd:l.Nodup) (nv:∀x,(v x).Nodup)
 (dis:∀x y,x≠y→Apart (v x) (v y)) (f:Wf A R) (gauss:∀p,flux i (l.flatMap v) p f=fun _=>0)
 (s:Config A) (x y:X) (mx:x∈l) (my:y∈l):
 S l (red (T i v f s) x y)=0:=by
 by_cases eq:x=y
 · subst y;apply zeros;intro k _;simp [red]
 · let q:=T i v f s
   have sq:=same l (q x y) (fun k=>red q x y k+(if k=x then q x y x else 0)+(if k=y then q x y y else 0)) (fun k _=>offdiag q x y k eq)
   rw [plus,plus,picker l nd x,picker l nd y,ite_eq_left mx,ite_eq_left my] at sq
   have g:=total i v l f s x y;rw [ground _ _ _ _ _ gauss] at g
   change S l (q x y)=0 at g
   have d:=contacts i ii (v x) (v y) (nv x) (nv y) (dis x y eq) f s
   change q x y x+q x y y=0 at d
   change S l (red q x y)=0;grind

theorem raw_pairs (l:List X) (ok:l.Nodup) (a:X) (na:a∉l) (q:X→X→X→R):pairs l (red q a)=pairs l (q a):=by
 induction l with
 | nil=>rfl
 | cons b l ih=>
   have B:=List.nodup_cons.mp ok
   have h:a≠b:=fun e=>na (e ▸ (.head _))
   have nn:a∉l:=fun p=>na (.tail _ p)
   have sub:=same l (red q a b) (q a b) (fun k hk=>by
      have x:a≠k:=fun e=>nn (e ▸ hk);have y:b≠k:=fun e=>B.1 (e ▸ hk)
      simp [red,h,y,Ne.symm x])
   rw [pairs,pairs,sub,ih B.2 nn]
theorem raw_triples (l:List X) (nd:l.Nodup) (q:X→X→X→R):triples l (red q)=triples l q:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>have b:=List.nodup_cons.mp nd;rw [triples,triples,raw_pairs l b.2 a b.1,ih b.2]
theorem null (i:R) (ii:i*i= -1) (v:X→List A) (l:List X) (nd:l.Nodup) (nv:∀x,(v x).Nodup)
 (dis:∀x y,x≠y→Apart (v x) (v y)) (f:Wf A R) (gauss:∀p,flux i (l.flatMap v) p f=fun _=>0)
 (s:Config A): triples l (T i v f s)=0:=by
 let q:=T i v f s;let Q:=red q
 have a (x y:X):Q x y x=0:=by simp [Q,red]
 have b (x y:X):Q x y y=0:=by simp [Q,red]
 have c (x y z:X):Q x y z= -Q x z y:=by
   change (if x=y ∨ y=z ∨ z=x then 0 else q x y z)= -(if x=z ∨ z=y ∨ y=x then 0 else q x z y)
   by_cases H:x=y ∨ y=z ∨ z=x
   · have G:x=z ∨ z=y ∨ y=x:=by grind
     rw [ite_eq_left H,ite_eq_left G];grind
   · have G:¬(x=z ∨ z=y ∨ y=x):=by grind
     rw [ite_eq_right H,ite_eq_right G]
     exact sw2 i ii (v x) (v y) (v z) (nv z) (dis y z (by grind)) f s
 have d (x y z:X):Q x y z=Q z x y:=by
   change (if x=y ∨ y=z ∨ z=x then 0 else q x y z)=(if z=x ∨ x=y ∨ y=z then 0 else q z x y)
   by_cases H:x=y ∨ y=z ∨ z=x
   · have G:z=x ∨ x=y ∨ y=z:=by grind
     rw [ite_eq_left H,ite_eq_left G]
   · have G:¬(z=x ∨ x=y ∨ y=z):=by grind
     rw [ite_eq_right H,ite_eq_right G]
     have B:=sw1 i ii (v x) (v z) (v y) (nv z) (dis x z (by grind)) f s
     have C:=sw2 i ii (v x) (v y) (v z) (nv z) (dis y z (by grind)) f s
     change triple8 i (v x) (v y) (v z) f s=triple8 i (v z) (v x) (v y) f s;grind
 have E:=incidence l Q a b c d
 have r:=pair_same l (fun x y=>S l (Q x y)) (fun _ _=>0) (fun x y hx hy=>vanish_row i ii v l nd nv dis f gauss s x y hx hy)
 have z (t:List X):pairs t (fun _ _=>(0:R))=0:=by
   induction t with
   | nil=>rfl
   | cons a t ih=>rw [pairs,zeros t _ (fun _ _=>rfl),ih];grind
 rw [r,z] at E;change triples l q=0;rw [←raw_triples l nd q];exact E.symm
#print axioms null
end LQG.Geometry.CyclicTangentWard
