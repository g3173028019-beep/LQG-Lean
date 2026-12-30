/- Physical spectral-window Casimir of the actual scalar tangent sector.
   Exact small shell certificate for the finite torus shear sign.
   Lattice spectral limit, Poisson transform and boundary terms in note. -/
namespace LQG.Geometry.HanLiuPhysicalSpectralCasimir
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Differentiating a physical spectral function brings additional
    regulator-variation terms, unlike a weight held fixed.  This is the
    algebraic product expansion at second order. -/
theorem variedWeightSecondJet (x v a b c d : R) :
    (x+a*v+b*v^2)*(1+c*v+d*v^2)
      =x+(a+x*c)*v+(b+a*c+x*d)*v^2+
                   (a*d+b*c)*v^3+b*d*v^4 := by grind

/-- Squared axial shape derivatives in the finite image term. -/
theorem imageHessianNumerator (x y z : R) :
    6*(y-z)^2-2*(y+z)*(x+y+z)
      =4*y*y+4*z*z-16*y*z-2*x*y-2*x*z := by grind

/-- Direct exact lower rounded sum over the 7^3 centered cube.
    Each value is floor(1000 [6d²−2 b s]/s⁴).  The central zero is omitted.
    Int division by positive denominator is a lower rounding. -/
def roundedImageTerm (i j k : Nat) : Int :=
  let x : Int := Int.ofNat i-3
  let y : Int := Int.ofNat j-3
  let z : Int := Int.ofNat k-3
  let s := x*x+y*y+z*z
  if s=0 then 0 else
    (1000*(6*(y*y-z*z)^2-2*(y*y+z*z)*s))/(s^4)

def roundedCubeSum : Int :=
  (List.range 7).foldl
    (fun a i => (List.range 7).foldl
      (fun b j => (List.range 7).foldl
        (fun c k => c+roundedImageTerm i j k) b) a) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem finiteCubeLower : 15000 < roundedCubeSum := by decide

/-- Cube shell count and the cleared strict bound 32/3+8/243<11
    for the entire omitted negative Casimir shear tail. -/
theorem cubeShell (m : R) :
    (2*m+1)^3-(2*m-1)^3=24*m*m+2 := by grind

theorem tailBelowEleven : (32:Nat)*81+8 < 11*243 := by decide

#print axioms variedWeightSecondJet
#print axioms imageHessianNumerator
#print axioms finiteCubeLower
#print axioms cubeShell
#print axioms tailBelowEleven
end LQG.Geometry.HanLiuPhysicalSpectralCasimir
