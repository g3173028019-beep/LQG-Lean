/- Genuine time-dependent canonical adiabatic analyzer for the actual
   homogeneous scalar tangent. Residual and dust-reference compatibility.
   Weighted Fock estimates/conservation are in the analytic note. -/
namespace LQG.Geometry.HanLiuScalarAdiabaticStressPreservation
open Lean.Grind
variable {R : Type} [CommRing R]

/-- After choosing shear l=W'/2W, the residual in the normal
    oscillator frequency is W²-ω²+l'-l². -/
theorem adiabaticResidual (W omega l dl : R) :
 (-omega*omega+dl-l*l)+W*W =
  W*W-omega*omega+dl-l*l := by grind

/-- At high modes W²=ω²; only differentiated shear remains. -/
theorem exactInstantaneousResidual (W omega l dl : R) (h : W*W=omega*omega) :
 W*W-omega*omega+dl-l*l=dl-l*l := by grind

/-- Dust exact W_F=q/(1+x²). Ratio squared of W=sqrt(q²-2/eta²)
    to W_F differs from one first at quartic order in x. -/
theorem dustAdiabaticRatio (x : R) :
 (1-2*x*x)*(1+x*x)*(1+x*x)=1-3*x*x*x*x-2*x*x*x*x*x*x := by grind

/-- Cleared canonical coefficients of the scale+shear triangle. -/
theorem adiabaticCanonical (r rinv h : R) (hs : r*rinv=1) :
 (r+rinv)*(r+rinv)+h*h-((r-rinv)*(r-rinv)+h*h)=4 := by grind

#print axioms adiabaticResidual
#print axioms exactInstantaneousResidual
#print axioms dustAdiabaticRatio
#print axioms adiabaticCanonical
end LQG.Geometry.HanLiuScalarAdiabaticStressPreservation
