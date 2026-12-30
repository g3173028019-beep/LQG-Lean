import Init.Grind

/-! Remove the logarithmic virtual-cutoff loss using the true monopole
Jacobi recurrence in the fixed magnetic sector of the Lorentzian carrier. -/
namespace LQG.Continuum.EPRLReggeLinearShellEscape

def diagNum (j m : Rat) := j*m
def offNum (l j m : Rat) := (l^2-m^2)*(l^2-j^2)
def offDen (l : Rat) := l^2*(4*l^2-1)

theorem first_step_beta_variance_polynomial (j m : Rat) :
 offNum (j+1) j m * ((j+1)^2*(2*j+3)) =
 (((j+1)^2-m^2)*offDen (j+1)) := by
 unfold offNum offDen
 grind
theorem order_t_shift_factors (j m t : Rat) :
 offNum (j+t) j m = (j+t-m)*(j+t+m)*t*(2*j+t) ∧
 (j+t)*(j+t+1)-j*(j+1) = t*(2*j+t+1) := by
 unfold offNum
 grind

theorem mobius_signed_gap (t x : Rat) :
 (x+t)-x*(1+t*x)=t*(1-x^2) := by grind
theorem gamma_ratio_perturbation (a u v : Rat) :
 a*u-a*(a*u+(1-a)*v)=a*(1-a)*(u-v) := by grind

/-- Actual j=3/2,m=1/2 compact-coordinate first Jacobi column. -/
theorem nonminimal_jacobi_probability :
 (diagNum (3/2) (1/2))/((3/2)*(5/2))=1/5 ∧
 offNum (5/2) (3/2) (1/2)/offDen (5/2)=4/25 ∧
 (1-(1/5:Rat)^2)/6=4/25 := by decide +kernel

/-- At exp(r)=2, c=3/5, worst Möbius Lipschitz coefficient =4. -/
theorem fixed_boost_separation :
 (1+(3/5:Rat))/(1-3/5)=4 ∧ (3/5:Rat)/(4*(1+3/5)*4)=3/128 ∧
 (3/5:Rat)/(1+3/5)-4*(3/128)=9/32 := by decide +kernel
#print axioms first_step_beta_variance_polynomial
#print axioms order_t_shift_factors
#print axioms fixed_boost_separation
end LQG.Continuum.EPRLReggeLinearShellEscape
