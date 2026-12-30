/- Original signed planar Einstein--massless scalar Gaussian clock.
   Finite algebra for anisotropic scale weight and composite volume/shear
   charge. Curvature component scaling and actual graph transfer in note. -/
namespace LQG.Geometry.HanLiuPlanarDilationalCharge
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Determinant weight and the inverse longitudinal metric weight
    combine to the SAME inverse scale as the kinetic Hamiltonian. -/
theorem longitudinalWeight (s si a b : R) (h : s*si=1) :
    si*a+s*si*si*b=si*(a+b) := by grind

/-- Christoffel/Riemann component scale factor multiplication.
    Each longitudinal derivative brings one inverse longitudinal scale;
    the cancelled index pair contributes identity. -/
theorem componentWeight (sk sl sj sm im ii iy : R) (hm : sm*im=1) :
    (sk*sm*ii*iy)*(sl*sj*im*iy)=sk*sl*sj*ii*iy^2 := by grind

/-- Composite charge is the integrated y momentum trace direction,
    written in directly geometric volume/shear rates on a diagonal
    homogeneous solution. -/
theorem geometricComposite (x y z : R) :
    (y-x)+(y-z)-2*(x+y+z)=3*(y-(x+y+z)) := by grind

/-- Exact conservation in the longitudinally homogeneous kinetic-plus-
    gradient model after using signed-energy conservation.  Cleared
    factor: J_yx' + J_yz' - 2 V'' - 3κ C/2 =0. -/
theorem sourcedComposite (k C U : R) :
    2*(2*k*U)-(-3*k*C+4*k*U)-3*k*C=0 := by grind

/-- Transverse two rates enter with opposite signs, giving the
    independent trace-free transverse shear charge. -/
theorem transverseDifference (x y z : R) :
    (y-z)-(y-x)=x-z := by grind

#print axioms longitudinalWeight
#print axioms componentWeight
#print axioms geometricComposite
#print axioms sourcedComposite
#print axioms transverseDifference
end LQG.Geometry.HanLiuPlanarDilationalCharge
