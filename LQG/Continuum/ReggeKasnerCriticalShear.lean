import Std
/-! Distinct transverse Kasner exponents: the exact critical boost
orbit has a conserved shear. Its finite-proper-time singular endpoint
is strictly timelike, rather than the LRS null wall. -/
namespace LQG.Continuum.KasnerShear
open Lean.Grind Std
variable {R:Type} [CommRing R]
def delta (z j:R):R:=4*z-3*z^2-j^2
def nu (z j:R):R:=z^2-j^2
def ynum (z j:R):R:=2*delta z j*(z+j)-4*nu z j
def znum (z j:R):R:=2*delta z j*(z-j)-4*nu z j
/-- Puiseux-free first-integral combination: Dz=X(YR+ZQ);
J=X(ZQ-YR); D P=−X² QR follows from true strut stationarity. -/
theorem constrained_integrals (X Y Z Q T d z j p:R)
 (volume:d*z=X*(Y*T+Z*Q))(shear:j=X*(Z*Q-Y*T))
 (lapse:d*p= -X^2*Q*T):
 (d*z)^2-j^2+4*d*p*(Y*Z)=0:=by
 rw [volume,shear];have h:4*d*p*(Y*Z)=4*(d*p)*(Y*Z):=by grind
 rw [h,lapse];grind
/-- Actual unreduced curvature of the adaptive endpoint energy. Both
sides multiplied by Δ²(z²−j²)² X³/(V P⁴). No LRS reduction. -/
theorem time_hessian_numerator (z j:R):
 128*z*(1-z)*nu z j-8*nu z j*(ynum z j+znum z j)-2*ynum z j*znum z j
 =8*(4-delta z j)*nu z j*delta z j:=by
 simp only [delta,nu,ynum,znum];grind
/-- Compare one non-LRS exact input with the analytic three-axis
evaluation at the initial physical interior node. -/
theorem physical_sample :
 let z:Rat:=7/8
 let j:Rat:= -7/24
 let p:Rat:= -1/4
 let a:Rat:=4*p^2*z/delta z j
 let y:Rat:=p^2*(2/(z-j)-4/delta z j)
 let h:Rat:=p^2*(2/(z+j)-4/delta z j)
 (3/7:Rat)*(6/7)+(9/7)*p/z=0 ∧ delta z j=161/144 ∧
 a=9/46 ∧ y= -75/644 ∧ h= -3/322 ∧ -(a/z+y+h)= -9/92 ∧
 ((1-7/24)/2:Rat)=17/48:=by decide +kernel
#print axioms constrained_integrals
#print axioms time_hessian_numerator
#print axioms physical_sample
end LQG.Continuum.KasnerShear
