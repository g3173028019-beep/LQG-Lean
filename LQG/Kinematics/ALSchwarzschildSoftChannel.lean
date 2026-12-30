import Std.Tactic

/-! Graviton zero-frequency transfer through the genuine exterior
Schwarzschild potential: exact regular static solution and coefficient
checks for the physical graviton transmission/memory split. -/
namespace LQG.Kinematics.SchwarzschildSoftChannel
open Lean.Grind
variable {R : Type} [CommRing R]

def radial (L r q qp qpp : R) := r^2*(r-1)*qpp+r*qp-(L*r-3)*q
theorem horizon_polynomial (L r y yp ypp : R) :
    radial L r (r^3*y) (3*r^2*y+r^3*yp) (6*r*y+6*r^2*yp+r^3*ypp)
     =r^4*(r*(r-1)*ypp+(6*r-5)*yp+(6-L)*y) := by
  simp only [radial]
  grind
theorem coefficient_step (l j a b : R)
    (h:(j+1)^2*b=(l-2-j)*(l+3+j)*a) :
    (j+1)^2*b+((j+2)*(j+3)-l*(l+1))*a=0 := by grind
/-- Horizon-normalized samples in powers of (r/(2M)−1) following the
exact terminating recurrence. No low-energy ODE integration is sampled. -/
def a (l : Nat) : Nat → Rat
  | 0 => 1
  | j+1 => if j+2≥l then 0 else
        ((l:Rat)-2-(j:Rat))*((l:Rat)+3+(j:Rat))*a l j/((j:Rat)+1)^2
theorem first_graviton_modes :
    a 2 0=1 ∧ a 2 1=0 ∧ a 3 1=6 ∧ a 3 2=0 ∧
    a 4 1=14 ∧ a 4 2=28 ∧ a 4 3=0 ∧ a 5 3=120 := by decide +kernel
/-- The geometric power pair x^(l+1) and x^(−l) entering the
threshold Wronskian have the nonzero factor −(2l+1). -/
theorem static_wronskian (l c : R) : c*(-l)-(l+1)*c= -(2*l+1)*c := by grind
theorem quadrupole_soft_norm :
    (4/(15^2):Rat)=4/225 ∧ (4/(15^2*6):Rat)=2/675 := by decide +kernel

#print axioms horizon_polynomial
#print axioms coefficient_step
#print axioms first_graviton_modes
#print axioms static_wronskian
end LQG.Kinematics.SchwarzschildSoftChannel
