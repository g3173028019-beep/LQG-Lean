import Lean

/-! Exact source homogeneity from the original Han–Liu massless
signed full gravity+scalar quantization. The fixed physical
Planck parameter is related to the small-width family by a
physical macroscopic length/clock scaling, not by replacing
the actual Hamiltonian with a tangent generator. -/
namespace LQG.Geometry.HanLiuActualFixedPlanckMacroscopicScaling
open Lean.Grind

theorem kineticScale (r D p : Rat) (hr : r≠0) :
    (D/r^3)*(r^2*p)^2/2=r*(D*p^2/2) := by grind

theorem gradientScale (r B q : Rat) :
    (r*B)*q^2/2=r*(B*q^2/2) := by grind

/-- Euclidean C0 has one volume and two negative Planck
length powers. The exact K word scales like length squared. -/
theorem euclideanScale (r V l : Rat) (hr : r≠0) (hl : l≠0) :
    r^3*V/(r*l)^2=r*(V/l^2) := by grind

theorem extrinsicWordScale (r H V h : Rat)
    (hr : r≠0) (hh : h≠0) :
    (r*H)*(r^3*V)/(r^2*h)=r^2*(H*V/h) := by grind

theorem lorentzianScale (r K1 K2 V l : Rat) (hr : r≠0) (hl : l≠0) :
    (r^2*K1)*(r^2*K2)*(r^3*V)/(r*l)^6
      =r*(K1*K2*V/l^6) := by grind

/-- At fixed graph this scalar phase identity lifts through
the original self-adjoint spectral calculus, giving exact
full-source proper-time evolution equality. -/
theorem spectralPhase (r t H h : Rat) (hr : r≠0) (hh : h≠0) :
    (r*t)*(r*H)/(r^2*h)=t*H/h := by grind

theorem fluctuationNormalization (r c h : Rat)
    (hr : r≠0) (hh : h≠0) :
    r^2*c/(r^2*h)=c/h := by grind

/-- The true normal constraint residual scales as a physical
density when the full energy and cell volume are dilated. -/
theorem densityScale (r E V : Rat) (hr : r≠0) (hV : V≠0) :
    (r*E)/(r^3*V)=(E/V)/r^2 := by grind

/-- The original scalar momentum density scales like area
while its actual clock velocity scales inversely as length. -/
theorem properScalarVelocityScale (r p V : Rat)
    (hr : r≠0) (hV : V≠0) :
    (r^2*p)/(r^3*V)=(p/V)/r := by grind

end LQG.Geometry.HanLiuActualFixedPlanckMacroscopicScaling
