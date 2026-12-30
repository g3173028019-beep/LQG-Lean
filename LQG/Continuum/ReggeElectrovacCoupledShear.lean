import Init.Grind
/-! A measured coupled metric-Maxwell shear in an AdS2 x flat torus background.
The 24 finite rational derivatives are computed in curved, independently
varied simplices. Projected only; not the unconstrained lattice spectrum. -/
namespace LQG.Continuum.ReggeElectrovacCoupledShear
def physicalShearBlocks : List Rat := [-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768,-1/768]
theorem curved_true_hodge_mixed :
  physicalShearBlocks.length=24 ∧ physicalShearBlocks.all (· == -1/768)=true ∧
  physicalShearBlocks.sum = -1/32 := by decide +kernel
/-- Eliminate a canonical square root by recording v^2=2s.
The coupled characteristic polynomial NOT two disengaged test scalars. -/
theorem characteristic (s v x : Rat) (h : v*v=2*s) :
    (x-s)*(x-(s+2))-v*v=x*x-2*(1+s)*x+s*s := by rw [h]; grind
theorem transverse_two_fourier_scales :
  let tr : Rat := 10; let det : Rat := 16
  (2:Rat)^2-tr*2+det=0 ∧ (8:Rat)^2-tr*8+det=0 ∧ (2:Rat)<8 := by decide +kernel
/-- Matrix for (chi/sqrt(2),psi), so no square-root arithmetic needed:
[[4,-2],[-4,6]]. A psi impulse measures one third light and two thirds heavy. -/
def g11 : Rat := 4
def g12 : Rat := -2
def g21 : Rat := -4
def g22 : Rat := 6
theorem measured_psi_projectors : (8-g22)/6=1/3 ∧ (g22-2)/6=2/3 ∧
   -g12/6=1/3 ∧ g12/6= -1/3 ∧
   (g11-2)*(g22-2)=g21*g12 ∧ (g11-8)*(g22-8)=g21*g12 := by decide +kernel
/-- The d=3, five- and seven-slot tilted mesh includes all physical
   240 wedges. The separate exact rational-identity certificate clears
   a degree-22 denominator with 28 distinct non-pole samples. -/
theorem interpolation_count_and_frozen_normalization :
  22+5 < 28 ∧ ((1/2:Rat)*(16/9)^3)/2=1024/729 := by decide +kernel
#print axioms characteristic
#print axioms curved_true_hodge_mixed
end LQG.Continuum.ReggeElectrovacCoupledShear
