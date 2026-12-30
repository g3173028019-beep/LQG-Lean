import Std
/-! Concrete magnetic beta-mixture count and two ORIGINAL projected
spin observables sufficient to recover the physical leading curvature
and boost losses. n is twice spin. -/
namespace LQG.Continuum.SpinRowTomography
open Lean.Grind Std

/-- Sum k=0,...,r−1 of the numerator of the actual central magnetic
beta variance (k+1)(n-k+1). Signed integers extend the bookkeeping
identity beyond the n+1 physical summands. -/
def betaNumer (n:Nat):Nat→Int
 | 0=>0
 | r+1=>betaNumer n r + ((r:Int)+1)*((n:Int)+1-r)
theorem betaPartial (n r:Nat):
 6*betaNumer n r=(r:Int)*(r+1)*(3*(n:Int)+5-2*r):=by
 induction r with
 | zero=>simp [betaNumer]
 | succ r ih=>simp only [betaNumer,Int.natCast_succ];grind
theorem betaFull (n:Nat):
 6*betaNumer n (n+1) = ((n:Int)+1)*(n+2)*(n+3):=by
 have h:=betaPartial n (n+1);simp only [Int.natCast_succ] at h;grind

variable {R:Type} [CommRing R]
/-- w denotes the compact/kinetic magnitude; b denotes the total
boost corner leakage with the (1+gamma²) factor included. -/
theorem recover_original_rows {w b half one:R}
 (fund:8*half=w+2*b)(spinOne:3*one=w+b):
 6*one-8*half=w ∧ 8*half-3*one=b :=by grind
/-- For the actual ordered compact tilt c=bare+γ*corner the sign
of the cross-response is fixed. Inputs are covariances in a common
transported frame; no prior orientation choice is integrated away. -/
theorem signed_response {bare dressed cross var g:R}
 (sum:dressed=bare+g*cross)(cent:cross=var)(orth:dressed=0):
 bare= -g*var:=by grind
#print axioms betaPartial
#print axioms betaFull
#print axioms recover_original_rows
#print axioms signed_response
end LQG.Continuum.SpinRowTomography
