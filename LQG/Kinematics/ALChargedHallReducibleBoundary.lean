import LQG.Kinematics.ALCoherentWilsonEvaluationCost
/-! A genuine SU(2) two-flower near a commuting orbit. Angular
weight m appears only after |m| transverse heat insertions; this
is why a missing charged evaluation has norm squared O(ξ^(2|m|)).
The outside charge statement is for the entire family, not a
list of weights chosen as examples. -/
namespace LQG.Kinematics.ChargedHallBoundary
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusFlat
section
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem true_tilt (u h:Spin R)(t p c:R)(v:u.val.v=⟨t*p,0,t*c⟩)(unit:p^2+c^2=1):
 (word u h).tr=2-4*t^2*(h.val.v.y^2+(h.val.v.x*c-h.val.v.z*p)^2):=by
 rw [trace_defect];dsimp [size];rw [v]
 have e:=congrArg (fun v:R=>v*t^2*h.val.v.y^2) unit
 dsimp [V.dot,V.cross];grind
theorem integrate_frame (a b x y d:R):
 (a+b)*(a*(x^2+y^2)+b*((x-d)^2+y^2))=
 ((a+b)*x-b*d)^2+(a+b)^2*y^2+a*b*d^2:=by grind
end
/-- Laurent coefficients of (2−z−z⁻¹)^n, z=e^(2iφ), i.e.
the actual compact stabilizer Fourier response to (4 sin²φ)^n. -/
def coeff : Nat→Int→Int
 | 0,m=>if m=0 then 1 else 0
 | n+1,m=>2*coeff n m-coeff n (m-1)-coeff n (m+1)
theorem outside (n:Nat)(m:Int)(out:(n:Int)<m ∨ m< -(n:Int)):coeff n m=0:=by
 induction n generalizing m with
 | zero=>
   have off:m≠0:=by omega
   simp only [coeff,if_neg off]
 | succ n ih=>
   have a:=ih m (by omega)
   have b:=ih (m-1) (by omega)
   have c:=ih (m+1) (by omega)
   simp only [coeff,a,b,c];omega
theorem first_mode (n:Nat):coeff n (n:Int)=(-1:Int)^n:=by
 induction n with
 | zero=>decide
 | succ n ih=>
   have a:=outside n (n+1) (by omega)
   have b:=outside n (n+2) (by omega)
   change 2*coeff n (n+1)-coeff n ((n+1)-1)-coeff n ((n+1)+1)=_
   rw [show ((n:Int)+1)-1=n by omega, show ((n:Int)+1)+1=n+2 by omega,a,ih,b]
   grind
theorem symmetric_mode (n:Nat)(m:Int):coeff n (-m)=coeff n m:=by
 induction n generalizing m with
 | zero=>by_cases z:m=0 <;> simp [coeff,z]
 | succ n ih=>
   simp only [coeff,show -m-1= -(m+1) by omega,show -m+1= -(m-1) by omega,ih]
   omega
#print axioms true_tilt
#print axioms integrate_frame
#print axioms outside
#print axioms first_mode
end LQG.Kinematics.ChargedHallBoundary
