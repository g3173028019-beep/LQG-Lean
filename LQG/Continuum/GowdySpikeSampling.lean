import Init.Grind
/-! Actual two-polarization vacuum-Gowdy true-spike density, periodic
constraint primitives and invariant central Kasner check. -/
namespace LQG.Continuum.GowdySpikeSampling
/-- In the exact Ernst quadrature dQ2 = 2t star dP0 for Fourier cosine
P0=F(t)cos x. Its spatial primitive has coefficient q=2tF'. -/
theorem dual_bessel (t f fp fpp : Rat) (eqn : t*fpp+fp + t*f=0) :
 -t*(2*fp+2*t*fpp)=2*t^2*f := by
 have z := congrArg (fun x : Rat => -2*t*x) eqn
 grind
/-- On the limiting layer c=(1-r²)/(1+r²), s=2r/(1+r²).
The normalized squared angular velocity and the spatial potential must
BOTH enter the actual Einstein Hamiltonian density. -/
theorem layer_circle (r : Rat) :
 (1-r^2)^2+(2*r)^2=(1+r^2)^2 := by grind
theorem full_density (r a : Rat) :
 ((1+r^2)+a*(1-r^2))^2+(2*a*r)^2-
 (1-a)^2*(1+r^2)^2=4*a*(1+r^2) := by grind
theorem exact_center_rapidities :
 (1+(1/2):Rat)=3/2 ∧ (1-(1/2):Rat)=1/2 ∧
 ((3/2:Rat)^2-(1/2:Rat)^2)=2 := by decide +kernel
theorem center_kasner :
 ((5/21:Rat)+(-4/21)+20/21=1) ∧
 ((5/21:Rat)^2+(-4/21)^2+(20/21)^2=1) ∧
 ((-16:Rat)*(5/21)*(-4/21)*(20/21)=6400/9261) := by decide +kernel
theorem seed_kasner :
 ((-3/13:Rat)+(4/13)+12/13=1) ∧
 ((-3/13:Rat)^2+(4/13)^2+(12/13)^2=1) ∧
 ((-16:Rat)*(-3/13)*(4/13)*(12/13)=2304/2197) := by decide +kernel
/-- Algebra form of the offset Poisson sampling kernel; integer-node
and midpoint numerators coincide, their denominators need not. -/
theorem node_and_midcell (q : Rat) :
 1-2*q+q^2=(1-q)^2 ∧ 1+2*q+q^2=(1+q)^2 ∧ 1-q^2=(1-q)*(1+q) := by grind
#print axioms full_density
#print axioms center_kasner
end LQG.Continuum.GowdySpikeSampling
