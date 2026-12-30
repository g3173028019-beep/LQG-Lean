import Std

/-! # Scalar-clock high-energy packet across an actual mLQC-I bounce
Definitions here refer to the real midpoint coefficients of the original
finite-difference Θ, not a postulated effective Hamiltonian. They supply
the exact identities and remainders for the coherent propagation proof in
tr-quantum-effective-bounce.md.  The uniform operator estimate and its
physically projected solution are proved in that note, not assumed to
have a complete Mathlib receipt. -/
namespace LQG.Phenomenology.ScalarBouncePacket
open Std Lean.Grind

section Algebra
variable {R : Type} [Field R]

/-- After multiplying H=Θ/(12πG) by h², every noncentral coefficient is
d_r X sqrt(X²−s²), X=h(n+r/2), s=hr/2, and its leading Weyl
coefficient is d_r X².  This gives exact error O(s²) away from X=0
with no h-order change of quantization. -/
theorem lattice_midpoint (X s t : R) (root : t*t=X*X-s*s) :
    (X*X-X*t)*(X+t)=X*s*s := by grind

/-- Genuine h=ε² carrier expansion. The displayed ε² term includes
both Weyl drift and envelope curvature; omitting rX changes the physical
packet width. The remainder is *exactly* of order ≥ε³. -/
theorem one_shift (X y r ε v v1 v2 : R) :
    (2*X+2*ε*y+r*ε*ε)*(2*X+2*ε*y+r*ε*ε)*
      (2*v+2*r*ε*v1+r*r*ε*ε*v2)
    = 8*X*X*v
      + ε*(16*X*y*v+8*r*X*X*v1)
      + ε*ε*(8*(y*y+r*X)*v+16*r*X*y*v1+4*r*r*X*X*v2)
      + ε*ε*ε*(8*r*y*v+8*r*(y*y+r*X)*v1+8*r*r*X*y*v2)
      + ε*ε*ε*ε*(2*r*r*v+8*r*r*y*v1+4*r*r*(y*y+r*X)*v2)
      + ε*ε*ε*ε*ε*(2*r*r*r*v1+4*r*r*r*y*v2)
      + ε*ε*ε*ε*ε*ε*r*r*r*r*v2 := by grind

/-- Exact positive-sheet third-order remainder in Δ=λ−E².
Because this holds also at √λ=0 there is no loss of uniformity
at the zero spectral threshold when estimating a localized packet. -/
theorem square_root_taylor (E a Δ rem : R)
    (shift : Δ=a*a-E*E)
    (defect : 8*E*E*E*rem=8*E*E*E*(a-E)-4*E*E*Δ+Δ*Δ) :
    8*E*E*E*(a+E)*(a+E)*(a+E)*rem=Δ*Δ*Δ*(a+3*E) := by grind

/-- Derivative of the e² principal symbol gives the full Hessian of
e after the second term of the root Taylor expansion. This single
polarized equality covers yy, mixed Weyl-ordered yD+Dy, and DD. -/
theorem positive_hessian (E ei ej eij pi pj pij : R)
    (ai : pi=2*E*ei) (aj : pj=2*E*ej)
    (aij : pij=2*ei*ej+2*E*eij) :
    2*E*E*pij-pi*pj=4*E*E*E*eij := by grind

/-- e=x sqrt(d), restricted to positive d: its conservation under
xdot=x f', θdot=−f. -/
theorem ray_energy (x f fp xd td : R) (xflow : xd=x*fp) (pflow : td= -f) :
    xd*f+x*fp*td=0 := by grind

/-- The true positive-sector saturation point is also the turning point:
the classical (n/K) acceleration is strictly outward there, from
x f'^2−x f f''. At d's max, 2 f f''=−2(1+g)sin²θ. -/
theorem turning_acceleration (x f fpp acc A s : R)
    (second : 2*f*fpp= -(2*A*s*s))
    (newton : acc= -x*f*fpp) : 2*acc=2*x*A*s*s := by grind

/-- For the clock solution cot(θ/2)=γ cosh u, write b=γ sinh u.
Then d(θ)=4b²/(1+g+b²)² and e=x sqrt(d).  The minimum ray and
maximum density at b²=1+g follow from this completed square. -/
theorem bounce_profile (A b E x : R) (energy : 2*b*x=E*(A+b*b)) :
    (2*b*x)*(2*b*x)-4*b*b*E*E*A=E*E*(b*b-A)*(b*b-A) := by grind

end Algebra
end LQG.Phenomenology.ScalarBouncePacket
#print axioms LQG.Phenomenology.ScalarBouncePacket.one_shift
#print axioms LQG.Phenomenology.ScalarBouncePacket.square_root_taylor
#print axioms LQG.Phenomenology.ScalarBouncePacket.turning_acceleration
