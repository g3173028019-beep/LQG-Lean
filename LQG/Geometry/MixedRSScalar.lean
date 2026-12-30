import LQG.Geometry.MixedGaussVolumeRegister
/-! Final positive-polynomial readout, with all square roots denoted
by explicit scalar witnesses. On each fixed occupation the local
spectral cubics identify these weights with the genuine positive
absolute values, not |expectation|. -/
namespace LQG.Geometry.MixedRSScalar
open Lean.Grind Std
open LQG.Geometry.MixedGaussVolumeRegister LQG.Geometry.MixedGaussRowSquare LQG.Geometry.NamedHeavyGaussWard
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.NamedMixedSquare LQG.Geometry.HalfGaussRSRadicand
open LQG.Geometry.LabeledPauliEdges (Config)
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast
theorem readout (i:R) (ii:i*i= -1) (l:List A) (nd:l.Nodup) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat)
 (u v r:R) (rr:r*r=factor p q) (inverse:v*r=1):
 u*triples l (square8 i (f p q) s)+v*pairs l (fun a b=>Q i a b (Q i a b f) p q s)=
 ((l.length:R)*((l.length:R)+2)-factor p q)*(u*((l.length:R)-2)+r)*f p q s:=by
 rw [halves i ii l nd f g s p q,mixed i ii l nd f g s p q]
 have e:v*factor p q=r:=by rw [←rr];grind
 grind
theorem deficit (n d k:R) (hk:d=n-2*k):n*(n+2)-d*(d+2)=4*k*(n+1-k):=by rw [hk];grind
#print axioms readout
end LQG.Geometry.MixedRSScalar
