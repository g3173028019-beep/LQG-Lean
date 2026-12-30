import LQG.Kinematics.PolymerWilsonSliceSpectrum
/-! Why a second-order flux eigenvalue gives the *actual positive area*
on this sector: positivity rules out a negative square-root component
even if the chosen square root initially mixes states. It is not
assumed to be diagonal on the Wilson network. Real coefficient tests
include both real and imaginary parts of a complex wavefunction. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Flux
open Lean.Grind
universe u v w
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure RealTests (X:Type v)(I:Type w)(R:Type u) [CommRing R] [LE R] where
 val:X→I→R
 difference:X→R→X→X
 value:∀x a y i,val (difference x a y) i=val x i-a*val y i
 inner:X→X→R
 nn:∀x,0≤inner x x
 definite:∀x,inner x x=0→∀i,val x i=0
 scalar:∀x y a,(∀i,val y i=a*val x i)→inner x y=a*inner x x
structure PosOp {X:Type v}{I:Type w}{R:Type u} [CommRing R] [LE R](T:RealTests X I R) where
 B:X→X
 linear:∀x a y i,T.val (B (T.difference x a y)) i=T.val (B x) i-a*T.val (B y) i
 positive:∀x,0≤T.inner x (B x)
theorem spectral_root {X I:Type}(T:RealTests X I R)(P:PosOp T)(r:R)(rp:0<r)(rr:r*r=2)(x:X)
 (square:∀i,T.val (P.B (P.B x)) i=2*T.val x i):
 ∀i,T.val (P.B x) i=r*T.val x i:=by
 let w:=T.difference (P.B x) r x
 have negative:∀i,T.val (P.B w) i=(-r)*T.val w i:=by
  intro i;dsimp [w];rw [P.linear,square,T.value];grind
 have sign:=P.positive w;have calcInner:=T.scalar w (P.B w) (-r) negative
 have zero:T.inner w w=0:=by
  have n:=T.nn w
  by_cases z:T.inner w w=0
  · exact z
  · have bad:=OrderedRing.mul_pos rp (show 0<T.inner w w by grind);grind
 intro i;have z:=T.definite w zero i;dsimp [w] at z;rw [T.value] at z;grind
theorem area {X I:Type}(T:RealTests X I R)(P:Port→PosOp T)(r scale:R)(rp:0<r)(rr:r*r=2)
 (x:X)(square:∀p i,T.val ((P p).B ((P p).B x)) i=2*T.val x i)(i:I):
 scale*(T.val ((P .a).B x) i+T.val ((P .b).B x) i+T.val ((P .c).B x) i)=
 (3*r*scale)*T.val x i:=by
 have a:=spectral_root T (P .a) r rp rr x (square .a) i
 have b:=spectral_root T (P .b) r rp rr x (square .b) i
 have c:=spectral_root T (P .c) r rp rr x (square .c) i;grind
#print axioms spectral_root
#print axioms area
end LQG.Kinematics.PetalOrientation.WilsonReference.Flux
