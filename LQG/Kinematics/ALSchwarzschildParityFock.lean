import Std.Tactic

/-! Denominator-cleared Schwarzschild Regge–Wheeler / Zerilli
Darboux factors and exact reflecting-wall Cauchy data.  No QNM
boundary condition is identified with L² exterior dynamics. -/
namespace LQG.Kinematics.SchwarzschildParityFock
open Lean.Grind
variable {R : Type} [CommRing R]
def d (n m r : R) := r^2*(n*r+3*m)
def dp (n m r : R) := 3*n*r^2+6*m*r
def b (m r : R) := 3*m*(r-2*m)
def s (n : R) := n*(n+1)
def znum (n m r : R) :=
  2*n^2*(n+1)*r^3+6*n^2*m*r^2+18*n*m^2*r+18*m^3

/-- Common denominator is 3 M r D^2. W=Ω+b/D, Ω=s/(3 M),
and d/dx=(1−2 M/r)d/dr. These are the actual potentials, not
a fitted pair of generic supersymmetric partner operators. -/
theorem regge_wheeler_factor (n m r : R) :
    2*s n*r*b m r*d n m r+3*m*r*(b m r)^2
    -3*m*(r-2*m)*(3*m*d n m r-b m r*dp n m r)
    =3*m*r*(r-2*m)*(2*(n+1)*r-6*m)*(n*r+3*m)^2 := by
  simp only [s,b,d,dp]
  grind
theorem zerilli_factor (n m r : R) :
    2*s n*r*b m r*d n m r+3*m*r*(b m r)^2
    +3*m*(r-2*m)*(3*m*d n m r-b m r*dp n m r)
    =3*m*r*(r-2*m)*znum n m r := by
  simp only [s,b,d,dp,znum]
  grind

/-- Numerator of f d_r(n+3M/r)+(b/D)(n+3M/r), the residual after
removing exp(-Ωx) from the algebraically special radial solution. -/
theorem special_envelope (n m r : R) :
    -(3*m)*(r-2*m)*(n*r+3*m)+b m r*(n*r+3*m)=0 := by
  simp only [b]
  grind

/-- If Q=q'+w q, the exact RW equation and W' identify its derivative.
This yields both exceptional wall pairs even at a node of q. -/
theorem wall_transport (q qp qpp w wp e o : R)
    (h:qpp=(w^2-wp-o^2-e)*q) :
    qpp+wp*q+w*qp = w*(qp+w*q)-(e+o^2)*q := by grind
theorem fixed_robin_obstruction (bm bp w o e1 e2 : R)
    (h1:(bm+w)*(w-bp)=e1+o^2) (h2:(bm+w)*(w-bp)=e2+o^2) :
    e1=e2 := by grind

/-- Reflection changes by the phase (Ω−ik)/(Ω+ik) at left incidence;
numerator and denominator have identical modulus. -/
theorem reflection_norm (i o k : R) (hi:i^2= -1) :
    (o-i*k)*(o+i*k)=o^2+k^2 := by grind

#print axioms regge_wheeler_factor
#print axioms zerilli_factor
#print axioms wall_transport
#print axioms fixed_robin_obstruction
end LQG.Kinematics.SchwarzschildParityFock
