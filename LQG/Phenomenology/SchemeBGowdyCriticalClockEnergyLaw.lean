import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyCriticalClockEnergyLaw

/-! Exact original paired Gaussian number/instantaneous clock
energy coefficient algebra. All-mode spectral laws, variance
integrals and probabilistic limits are analytical in the note. -/

section Field
variable {R : Type} [Field R]

theorem pair_rotation_creation (a b c d : R)
    (hc:2*c=(a+b)^2) (hd:2*d= -(a-b)^2)
    (h2:(2:R)≠0) :
    c+d=2*a*b := by
  have h : 2*(c+d)=4*a*b := by grind
  have hi:=Field.mul_inv_cancel h2
  grind

theorem pair_geometric_energy_variance
    (m n var : R)
    (hv:var=4*m^2*n*(n+1)) :
    var=4*m^2*n^2+4*m^2*n := by grind

theorem instantaneous_frequency_balance
    (x xi lambda omega : R)
    (hi:x*xi=1) (hl:4*lambda^2=4+xi^2)
    (hw:omega=2*x*lambda) :
    omega^2=4*x^2+1 := by grind

theorem instantaneous_scaling
    (q p Q P x lambda li : R)
    (hl:lambda*li=1)
    (hQ:Q=lambda*q^2) (hP:P=li*p^2) :
    x*lambda*(Q+P)=x*lambda^2*q^2+x*p^2 := by grind

theorem clock_critical_constant (a b tau delta : R)
    (hab:2*a*b=1) (hd:2*delta=a*tau) :
    4*b*delta=tau := by grind

theorem clock_ground_scaling
    (delta di b tau : R)
    (hi:delta*di=1) (h:4*b*delta=tau) :
    tau*di=4*b := by grind

theorem fluctuation_rescale
    (a b c d : R) : (a+b)^2=a^2+2*a*b+b^2 := by grind

end Field

#print axioms instantaneous_frequency_balance
#print axioms instantaneous_scaling
#print axioms clock_critical_constant
end LQG.Phenomenology.SchemeBGowdyCriticalClockEnergyLaw
