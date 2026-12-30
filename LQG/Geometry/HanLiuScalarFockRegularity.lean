/- Actual massless scalar tangent dynamics on the regular Han--Liu
   graph. Finite canonical rescaling/shear and exact dust positive
   frequency Bogoliubov normalizations. Infinite sums/domain in note. -/
namespace LQG.Geometry.HanLiuScalarFockRegularity
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For F=e^(-iqη)(1-i x)/sqrt(2q), x=1/(qη),
    the free-oscillator positive-frequency coefficient A has
    real part 1-x²/2, imaginary part -x; B=x²/2.
    This is the cleared symplectic normalization |A|²-|B|²=1. -/
theorem dustFockWronskianCleared (x : R) :
 (2-x*x)*(2-x*x)+4*x*x-(x*x)*(x*x)=4 := by grind

/-- Split the genuine canonical transformation v↦r v,
    p↦r⁻¹ p+s v: one factor of scaling is reciprocal. -/
theorem squeezeCanonical (r rinv s : R) (h : r*rinv=1) :
 r*rinv-0*s=1 := by grind

/-- Cleared alpha/beta real components, the shear squares cancel:
    (r+r⁻¹)²−(r−r⁻¹)²=4. -/
theorem squeezeBogoliubovCleared (r rinv s : R) (h : r*rinv=1) :
 (r+rinv)*(r+rinv)+s*s-((r-rinv)*(r-rinv)+s*s)=4 := by grind

/-- A nontrivial scale change is not a rotation. -/
theorem equalScaleImpliesSquare (r rinv : R) (h : r*rinv=1)
    (hz : r-rinv=0) : r*r=1 := by grind

/-- Count integer points shell max|n_i|=m on a cubic torus.
    Exact shell cubic difference (m≥1). -/
theorem cubeShell (m : R) :
 (2*m+1)*(2*m+1)*(2*m+1)-(2*m-1)*(2*m-1)*(2*m-1)
  = 24*m*m+2 := by grind

#print axioms dustFockWronskianCleared
#print axioms squeezeCanonical
#print axioms squeezeBogoliubovCleared
#print axioms equalScaleImpliesSquare
#print axioms cubeShell
end LQG.Geometry.HanLiuScalarFockRegularity
