import Init.Grind
/-! Transverse metric shape of a circular-loop Gowdy vacuum.  The
original-edge action limit and nonlinear ODE are analytic proofs in the notes. -/
namespace LQG.Continuum.ReggeCircularLoop
theorem shape_det (c s p q : Rat) (hc : c^2-s^2=1) (hp : p^2+q^2=1) :
    (c+s*p)*(c-s*p)-(s*q)^2=1 := by grind
theorem separate_angular_gradient (a b p q : Rat) (h : p^2+q^2=1) :
    (a*p-b*q)^2+(a*q+b*p)^2=a^2+b^2 := by grind
theorem wronskian_source (f g t k : Rat) :
    f*(g-(2/3:Rat)*t*k^2*f^3)-g*f=-(2/3:Rat)*t*k^2*f^4 := by grind
theorem curvature_coefficients :
    (1/6:Rat)+1/2=2/3 ∧ 2*(1/6:Rat)=1/3 := by decide +kernel
#print axioms shape_det
#print axioms wronskian_source
end LQG.Continuum.ReggeCircularLoop
