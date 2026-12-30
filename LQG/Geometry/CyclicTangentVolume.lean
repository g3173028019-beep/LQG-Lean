import LQG.Geometry.CyclicTangentWard
/-! Actual sign-weighted AL sum for an arbitrary number of distinct
non-coplanar moment-curve tangents. All its Gauss-space matrix elements
vanish, independently of external spins. -/
namespace LQG.Geometry.CyclicTangentVolume
open Lean.Grind Std
open LQG.Geometry.NamedMagneticPauli LQG.Geometry.LabeledPauliEdges
open LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.OrientedFluxContractions
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.CyclicTangentWard
variable {A X R:Type} [DecidableEq A] [DecidableEq X] [CommRing R]
theorem pairs_order {r:X→X→Prop} (l:List X) (order:l.Pairwise r) (f g:X→X→R)
 (eq:∀x,x∈l→∀y,y∈l→r x y→f x y=g x y):pairs l f=pairs l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have h:=List.pairwise_cons.mp order
   have E:=same l (f a) (g a) (fun y hy=>eq a (.head _) y (.tail _ hy) (h.1 y hy))
   rw [pairs,pairs,E,ih h.2 (fun x hx y hy=>eq x (.tail _ hx) y (.tail _ hy))]
theorem triples_order {r:X→X→Prop} (l:List X) (order:l.Pairwise r) (f g:X→X→X→R)
 (eq:∀x,x∈l→∀y,y∈l→∀z,z∈l→r x y→r y z→r x z→f x y z=g x y z):triples l f=triples l g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   have h:=List.pairwise_cons.mp order
   have E:=pairs_order l h.2 (f a) (g a) (fun y hy z hz yz=>eq a (.head _) y (.tail _ hy) z (.tail _ hz) (h.1 y hy) yz (h.1 z hz))
   rw [triples,triples,E,ih h.2 (fun x hx y hy z hz=>eq x (.tail _ hx) y (.tail _ hy) z (.tail _ hz))]

variable {K:Type} [Field K] [LE K] [LT K] [DecidableLT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
abbrev Ray (K:Type):=K×K×K
def det (a b c:Ray K):K:=a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+a.2.1*(b.2.2*c.1-b.1*c.2.2)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def curve (t:K):Ray K:=(1,t,t^2)
theorem vandermonde (x y z:K):det (curve x) (curve y) (curve z)=(y-x)*(z-x)*(z-y):=by simp only [curve,det];grind
def orientation (a b c:Ray K):R:=if 0<det a b c then 1 else if det a b c<0 then -1 else 0
def al (l:List X) (w:X→Ray K) (q:X→X→X→R):R:=triples l (fun a b c=>orientation (w a) (w b) (w c)*q a b c)
/-- Sign-cell statement; valid for every set of tangents retaining this
order-sign pattern, not just the moment curve itself. -/
theorem whole_cell (r:X→X→Prop) (w:X→Ray K) (l:List X) (ord:l.Pairwise r) (nd:l.Nodup)
 (positive:∀x,x∈l→∀y,y∈l→∀z,z∈l→r x y→r y z→r x z→0<det (w x) (w y) (w z))
 (i:R) (ii:i*i= -1) (v:X→List A) (nv:∀x,(v x).Nodup) (dis:∀x y,x≠y→Apart (v x) (v y))
 (f:Wf A R) (gauss:∀p,flux i (l.flatMap v) p f=fun _=>0) (s:Config A):
 al l w (T i v f s)=0:=by
 unfold al;rw [←null i ii v l nd nv dis f gauss s];apply triples_order l ord
 intro x hx y hy z hz xy yz xz
 rw [orientation,ite_eq_left (positive x hx y hy z hz xy yz xz)];grind
theorem noncoplanar (x y z:K) (xy:x<y) (yz:y<z):0<det (curve x) (curve y) (curve z):=by
 rw [vandermonde];exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
theorem moment_flower (u:X→K) (l:List X) (ord:l.Pairwise (fun x y=>u x<u y)) (nd:l.Nodup)
 (i:R) (ii:i*i= -1) (v:X→List A) (nv:∀x,(v x).Nodup) (dis:∀x y,x≠y→Apart (v x) (v y))
 (f:Wf A R) (gauss:∀p,flux i (l.flatMap v) p f=fun _=>0) (s:Config A):
 al l (fun x=>curve (u x)) (T i v f s)=0:=
 whole_cell (fun x y=>u x<u y) _ l ord nd (fun x _ y _ z _ xy yz _=>noncoplanar _ _ _ xy yz) i ii v nv dis f gauss s
#print axioms moment_flower
end LQG.Geometry.CyclicTangentVolume
