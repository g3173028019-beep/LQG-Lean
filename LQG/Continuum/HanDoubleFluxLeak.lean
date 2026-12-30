import Init.Grind
/-! Original Casimir cap, balanced center leakage and two independent
windings. This file checks the finite cap algebra and moment fixtures.
The true occupation asymptotic and signed torus saddle analysis are analytical. -/
namespace LQG.Continuum.HanDoubleFluxLeak
theorem slack_angular (ell e u : Int) (h : 3*ell+1=e+u) :
    3*ell-e=u-1 := by omega
theorem leakage_boost (ell e t u : Int) (h : 3*ell+1=e+u) :
    3*ell-t=u-1+(e-t) := by omega
theorem finite_magnetic_marginal :
    2*(184/105:Rat)+5/3=181/35 ∧ 4*(181/35:Rat)=724/35 := by decide +kernel
theorem tail_uniform_positive :
    let a : Rat := 1/630
    4*a*12+6*a^2*240+4*a^3*6720+a^4*241920 < 1/10 := by decide +kernel
theorem two_screening_traces : ((-1:Rat)+1)/2=0 ∧ (-1:Rat)*1= -1 := by
  decide +kernel
#print axioms finite_magnetic_marginal
#print axioms tail_uniform_positive
end LQG.Continuum.HanDoubleFluxLeak
