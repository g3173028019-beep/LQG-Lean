import LQG.Continuum.ReggeKasnerAdaptiveStrut
/-! A nontrivial exact family of the space-refined but time-DISCRETE
Kasner action. No continuum-time approximation is made. At each slab
write the logarithmic midpoint half increments as a,b,c and let
k_i=(1+a_i)/(1−a_i). For any ab+ac+bc=0, choose the new spatial
lengths k_i times the old and the new time step (kx ky kz) h. ALL
three momentum matches and both lapse constraints then hold exactly.
Physical volume is exactly linear at discrete clock readings.
This is the s=0 endpoint of the genuine finite-space prism family,
NOT an assertion about a finite-n prism with its angles suppressed. -/
namespace LQG.Continuum.KasnerPrism
open Lean.Grind Std
variable {R:Type}[CommRing R]
def forwardFactor (b c:R):R:=b+c+b*c
def backwardFactor (b c:R):R:=b+c-b*c
theorem zero_lapse_flux {a b c:R}(H:cycPair a b c=0):
 forwardFactor b c=(b+c)*(1-a) ∧ backwardFactor b c=(b+c)*(1+a):=by
 simp only [cycPair] at H;simp only [forwardFactor,backwardFactor];grind
/-- At adjacent spatial midpoints the two transverse face lengths are
multiplied by ky and kz. The contracted direction kx comes from the
two true boundary momenta, not a prescribed external clock geometry. -/
theorem edge_balance {a b c kx ky kz:R}(H:cycPair a b c=0)
 (X:kx*(1-a)=1+a):
 (kx*ky*kz)*forwardFactor b c=ky*kz*backwardFactor b c:=by
 obtain ⟨A,B⟩:=zero_lapse_flux H
 rw [A,B];grind
theorem all_arms {a b c kx ky kz:R}(H:cycPair a b c=0)
 (X:kx*(1-a)=1+a)(Y:ky*(1-b)=1+b)(Z:kz*(1-c)=1+c):
 let t:=kx*ky*kz
 t*forwardFactor b c=ky*kz*backwardFactor b c ∧
 t*forwardFactor a c=kx*kz*backwardFactor a c ∧
 t*forwardFactor a b=kx*ky*backwardFactor a b:=by
 have B:cycPair b a c=0:=by simp only [cycPair] at *;grind
 have C:cycPair c a b=0:=by simp only [cycPair] at *;grind
 exact ⟨edge_balance H X,by have F:=edge_balance (ky:=kx) (kz:=kz) B Y;grind,
  by have F:=edge_balance (ky:=kx) (kz:=ky) C Z;grind⟩
theorem true_time_residual (m a:V3 R):
 let V:=({x:=2*m.x*a.x,y:=2*m.y*a.y,z:=2*m.z*a.z}:V3 R)
 normalResidual m V=4*m.x*m.y*m.z*cycPair a.x a.y a.z:=by
 simp only [normalResidual,dot3,force,cycPair];grind
theorem exact_momentum_factors (m u:V3 R):
 let V:=({x:=2*m.x*u.x,y:=2*m.y*u.y,z:=2*m.z*u.z}:V3 R)
 let gradient:=scale (-1) (mx (einsteinMass m) V)
 let qgradient:=scale (-1) (force V)
 (incoming gradient qgradient 1).x= -4*m.y*m.z*backwardFactor u.y u.z ∧
 (outgoing gradient qgradient 1).x= -4*m.y*m.z*forwardFactor u.y u.z:=by
 simp only [incoming,outgoing,scale,sub,add3,mx,einsteinMass,dot3,
  force,backwardFactor,forwardFactor];grind
/-- Actual egress/ingress at the same level and the velocity relation.
The middle lengths form arithmetical means (not geometric means). -/
theorem positions (m a k:R)(ratio:k*(1-a)=1+a):
 k*(m-m*a)=m+m*a ∧ (m+m*a)-(m-m*a)=2*m*a:=by grind
def product (m:V3 R):R:=m.x*m.y*m.z
def diag (k q:V3 R):V3 R:=⟨k.x*q.x,k.y*q.y,k.z*q.z⟩
def many (k:V3 R)(initial:V3 R):Nat→V3 R
 | 0=>initial
 | i+1=>diag k (many k initial i)
def times (k initial:R):Nat→R
 | 0=>initial
 | i+1=>k*times k initial i
theorem time_is_volume (k initial:V3 R)(i:Nat):
 product (many k initial i)=times (product k) (product initial) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>simp only [many,times];rw [←ih];simp only [product,diag];grind
theorem cyclic_exponents {a b c d:R}(H:cycPair a b c=0):
 cycPair (d*a) (d*b) (d*c)=0:=by unfold cycPair at *;grind
/-- The ratio of the next step correction is physically identifiable:
at a nonflat limiting Kasner orbit it is (Σ pᵢ(pⱼ−1)(pₖ−1)) weighted
with all three products, so the exact leading adaptive time drift is
h_next=h+h²/t+O(h³). This stock leaf verifies the invariant numerator. -/
theorem clock_drift_numerator (p q r:R)(tr:p+q+r=1)(C:cycPair p q r=0):
 p*aexp q*aexp r+q*aexp p*aexp r+r*aexp p*aexp q=p*q*r:=by
 have F:p*q*r*cycPair p q r=0:=by rw [C];grind
 have T:p*q*r*(p+q+r)=p*q*r:=by rw [tr];grind
 simp only [aexp,cycPair] at *;grind
#print axioms all_arms
#print axioms true_time_residual
#print axioms exact_momentum_factors
#print axioms time_is_volume
#print axioms clock_drift_numerator
end LQG.Continuum.KasnerPrism
