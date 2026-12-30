import LQG.Geometry.MixedGaussRowSquare
/-! Transport two consecutive actual 1/2,1/2,j grasps, with unmeasured
magnetic spectators untouched, to the ordered pair dispersion formula. -/
namespace LQG.Geometry.NamedMixedSquare
open Lean.Grind Std LQG.Geometry.NamedHeavyGaussWard LQG.Geometry.NamedHeavyPairAction LQG.Geometry.MixedGaussRowSquare
open LQG.Geometry.LabeledPauliEdges (Config)
open LQG.Geometry.NamedMagneticPauli (put)
open LQG.Geometry.HalfHeavyPairOperator (T)
open LQG.Geometry.MixedVolumePairDifference (Tri diff)
open LQG.Geometry.MixedTripleMagneticCube (raw)
open LQG.Geometry.OrderedPairDispersion (spread)
variable {A R:Type} [DecidableEq A] [CommRing R]
def box (s:Config A) (a b:A) (u v:Bool):Config A:=fun t=>if t=a then u else if t=b then v else s t
def src (f:State A R) (s:Config A) (a b:A):Tri R:=fun p q u v=>f p q (box s a b u v)
theorem at_me (s:Config A) (a b:A):box s a b (s a) (s b)=s:=by funext k;unfold box;split <;> grind
theorem overwrite (s:Config A) (a b:A) (u v x y:Bool):
 box (box s a b u v) a b x y=box s a b x y:=by funext k;unfold box;by_cases h:k=a <;> by_cases t:k=b <;> simp [h,t]
theorem left (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) (a b:A) (p q:Nat) (u v:Bool):
 src (pair i a f) s a b p q u v=T (fun t k l=>src f s a b k l t v) u p q:=by
 have e:pack f (box s a b u v) a=fun t k l=>src f s a b k l t v:=by
   funext t k l;unfold pack src;congr 1;funext z;unfold put box;by_cases h:z=a <;> simp [h]
 change pair i a f p q (box s a b u v)=_;rw [at_s i ii,e,show box s a b u v a=u by simp [box]]
theorem right (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) {a b:A} (ab:a≠b) (p q:Nat) (u v:Bool):
 src (pair i b f) s a b p q u v=T (fun t k l=>src f s a b k l u t) v p q:=by
 have e:pack f (box s a b u v) b=fun t k l=>src f s a b k l u t:=by
   funext t k l;unfold pack src;congr 1;funext z;unfold put box;by_cases h:z=a <;> by_cases h':z=b <;> simp_all
 change pair i b f p q (box s a b u v)=_;rw [at_s i ii,e,show box s a b u v b=v by simp [box,Ne.symm ab]]
def difference (i:R) (a b:A) (f:State A R):State A R:=fun p q s=>pair i a f p q s-pair i b f p q s
theorem diff_chart (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) {a b:A} (ab:a≠b):
 src (difference i a b f) s a b=diff (src f s a b):=by
 funext p q u v;change src (pair i a f) s a b p q u v-src (pair i b f) s a b p q u v=_
 rw [left i ii,right i ii f s ab];rfl
def Q (i:R) (a b:A) (f:State A R):State A R:=fun p q s=>raw i (src f s a b) p q (s a) (s b)
theorem place (i:R) (f:State A R) (s:Config A) {a b:A} (ab:a≠b):
 src (Q i a b f) s a b=raw i (src f s a b):=by
 funext p q u v;change raw i (src f (box s a b u v) a b) p q _ _=_
 have e:src f (box s a b u v) a b=src f s a b:=by funext n m x y;simp only [src,overwrite]
 rw [e];simp [box,Ne.symm ab]
theorem twice (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) {a b:A} (ab:a≠b) (p q:Nat):
 Q i a b (Q i a b f) p q s=spread (V i f s p q) a b:=by
 have e:src (Q i a b (Q i a b f)) s a b=src (difference i a b (difference i a b f)) s a b:=by
   rw [place i _ s ab,place i _ s ab,LQG.Geometry.MixedVolumePairDifference.square i ii,diff_chart i ii _ s ab,diff_chart i ii _ s ab]
 have K:=congrFun (congrFun (congrFun (congrFun e p) q) (s a)) (s b)
 simp only [src,at_me] at K;rw [K]
 have dx:difference i a b f=mix 1 (-1) (pair i a f) (pair i b f):=by funext n m z;unfold difference mix;grind
 change pair i a (difference i a b f) p q s-pair i b (difference i a b f) p q s=_
 rw [dx,linear i ii,linear i ii];simp only [mix,spread,V];grind
#print axioms twice
end LQG.Geometry.NamedMixedSquare
