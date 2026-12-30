import LQG.Geometry.NamedHeavyPairAction
import LQG.Geometry.OrderedPairDispersion
/-! On the actual mixed magnetic node the contracted double Gauss
row equals the heavy Casimir squared. This closes the sum over
noncommuting half-to-heavy pair dispersions, before taking a trace. -/
namespace LQG.Geometry.MixedGaussRowSquare
open Lean.Grind Std LQG.Geometry.NamedHeavyGaussWard LQG.Geometry.NamedHeavyPairAction
open LQG.Geometry.MixedLegMagneticCasimir LQG.Geometry.OrientedTripleIncidence LQG.Geometry.OrderedPairDispersion
open LQG.Geometry.LabeledPauliEdges (Config)
open LQG.Geometry.WeightedTripleIncidence (scale)
open LQG.Geometry.HalfHeavyPairOperator (T)
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast
def factor (p q:Nat):R:=((p:R)+(q:R))*((p:R)+(q:R)+2)
def mix (r t:R) (f g:State A R):State A R:=fun p q s=>r*f p q s+t*g p q s
theorem linear (i:R) (ii:i*i= -1) (a:A) (r t:R) (f g:State A R):
 pair i a (mix r t f g)=mix r t (pair i a f) (pair i a g):=by
 funext p q s;simp only [mix,at_s i ii]
 change T (fun b=>comb r t (pack f s a b) (pack g s a b)) (s a) p q=_
 rw [tlin];rfl
theorem respects (i:R) (ii:i*i= -1) (a:A) (f:State A R):
 pair i a (cas f)=cas (pair i a f):=by
 funext p q s;rw [at_s i ii]
 change T (fun b=>C (pack f s a b)) (s a) p q=_
 rw [tcas];simp only [cas,C,at_s i ii]
theorem sum_right (i:R) (ii:i*i= -1) (a:A) (l:List A) (v:A→State A R):
 pair i a (su l v)=su l (fun b=>pair i a (v b)):=by
 induction l with
 | nil=>
   have E:su [] v=mix 0 0 (v a) (v a):=by funext p q s;simp only [su,S,mix];grind
   rw [E,linear i ii];funext p q s;simp only [mix,su,S];grind
 | cons b l ih=>
   have E:su (b::l) v=mix 1 1 (v b) (su l v):=by funext p q s;simp only [su,S,mix];grind
   rw [E,linear i ii,ih];funext p q s;simp only [mix,su,S];grind
theorem negpair (i:R) (ii:i*i= -1) (a:A) (f:State A R):
 pair i a (fun p q s=> -f p q s)=fun p q s=> -pair i a f p q s:=by
 have E:(fun p q s=> -f p q s)=mix (-1) 0 f f:=by funext p q s;unfold mix;grind
 rw [E,linear i ii];funext p q s;unfold mix;grind
def V (i:R) (f:State A R) (s:Config A) (p q:Nat) (a b:A):=pair i a (pair i b f) p q s
theorem both_rows (i:R) (ii:i*i= -1) (l:List A) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat):
 S l (fun a=>S l (V i f s p q a))=(factor (R:=R) p q)^2*f p q s:=by
 have H:=sum_pair i ii l f g
 let c:=factor (R:=R) p q
 have E (a:A):S l (V i f s p q a)=(-c)*pair i a f p q s:=by
   change su l (fun b=>pair i a (pair i b f)) p q s=_
   rw [←sum_right i ii,H,negpair i ii,respects i ii];simp only [c,factor,cas,C];grind
 have h:=same l _ _ (fun a _=>E a)
 rw [h,scale];change (-c)*su l (fun a=>pair i a f) p q s=_
 rw [H];simp only [c,factor,cas,C];grind
theorem physical (i:R) (ii:i*i= -1) (l:List A) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat):
 pairs l (spread (V i f s p q))=factor p q*((l.length:R)*((l.length:R)+2)-factor p q)*f p q s:=by
 have H:=sum_pair i ii l f g
 apply casimir l (V i f s p q) (fun a=>pair i a f p q s) (factor p q) (f p q s)
 · intro a;exact square i ii f s a p q
 · change su l (fun a=>pair i a f) p q s= -factor p q*f p q s;rw [H];simp only [factor,cas,C];grind
 · exact both_rows i ii l f g s p q
#print axioms physical
end LQG.Geometry.MixedGaussRowSquare
