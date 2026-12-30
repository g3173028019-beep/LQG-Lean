import Std

/-! Exact finite derivative coefficients for the published Hayward
geometric-series truncations. Analytic boundary-layer convergence
and continuum curvature growth are in the companion note. -/
namespace LQG.Phenomenology.GieselHaywardTruncationCurvatureLayer
open Std Lean.Grind

theorem odd_truncation_second_derivative (N : Rat) :
    18*(-N/2)+9*(-N*(N-2)/2)= -9*N*N/2 := by grind

theorem bounce_ricci_coefficient (n : Rat) :
    -(9/2)*(n+1)^2+6*(n+1)=(3/2)*(n+1)*(1-3*n) := by grind

theorem bounce_kretschmann_coefficient (N : Rat) :
    ((9/2)*N*N)^2+4*((3/2)*N)^2
      = (81/4)*N^4+9*N^2 := by grind

theorem first_truncation_exact :
    (-(9/2:Rat)*2^2+6*2)= -6 ∧
    (81/4:Rat)*2^4+9*2^2=360 := by decide +kernel

theorem boundary_layer_integral_coefficient :
    (81/4:Rat)/6=27/8 := by decide +kernel

theorem even_truncation_central_power (p : Rat) :
    p+2=(p/2+1)*2 ∧ 2*p+4=(p/2+1)*4 := by grind

end LQG.Phenomenology.GieselHaywardTruncationCurvatureLayer
#print axioms LQG.Phenomenology.GieselHaywardTruncationCurvatureLayer.bounce_kretschmann_coefficient
