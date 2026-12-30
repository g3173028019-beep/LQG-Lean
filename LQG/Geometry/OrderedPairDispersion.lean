import LQG.Geometry.TriplePairCounting
/-! A genuinely noncommutative dispersion identity: if the pair-vector
operators share a common physical Casimir and a Gauss row, no product
has been commuted in reducing the squared mixed-grasp sum. -/
namespace LQG.Geometry.OrderedPairDispersion
open Lean.Grind Std LQG.Geometry.OrientedTripleIncidence LQG.Geometry.TriplePairCounting
open LQG.Geometry.OrderedCircuitEnergy (pair_scale)
variable {X R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
theorem both (l:List X) (v:X→X→R):
 S l (fun a=>S l (v a))=S l (fun a=>v a a)+pairs l (fun a b=>v a b+v b a):=by
 induction l with
 | nil=>simp only [S,pairs];grind
 | cons a l ih=>simp only [S,plus,ih,pairs];grind
def spread (v:X→X→R) (a b:X):R:=v a a+v b b-(v a b+v b a)
theorem sum (l:List X) (v:X→X→R):
 pairs l (spread v)=(l.length:R)*S l (fun a=>v a a)-S l (fun a=>S l (v a)):=by
 have A:=both l v
 have B:=pairRows l (fun a=>v a a)
 have D:=pair_plus l (fun a b=>v a a+v b b) (fun a b=>(-1)*(v a b+v b a))
 rw [pair_scale] at D
 have E:=pair_same l (spread v) (fun a b=>v a a+v b b+(-1)*(v a b+v b a)) (by intros;unfold spread;grind)
 grind
theorem casimir (l:List X) (v:X→X→R) (d:X→R) (c f:R)
 (loc:∀a,v a a+2*d a=c*f) (ward:S l d= -c*f)
 (contract:S l (fun a=>S l (v a))=c^2*f):
 pairs l (spread v)=c*((l.length:R)*((l.length:R)+2)-c)*f:=by
 have h:=same l (fun a=>v a a+2*d a) (fun _=>c*f) (fun a _=>loc a)
 rw [plus,LQG.Geometry.WeightedTripleIncidence.scale,constant,ward] at h
 rw [sum,contract];grind
#print axioms casimir
end LQG.Geometry.OrderedPairDispersion
