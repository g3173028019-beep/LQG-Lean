import Std
namespace LQG.Phenomenology.ThiemannGenericDensityChannels
open Std Lean.Grind

/-- Four actual asymptotic stencil roots, in reciprocal pairs. Each
Interior cosine root is a separate half-line density channel. -/
def laurent (g h z : Rat) : Rat :=
  -(1+g)*(z^4+1)+4*g*(z^3+z)+2*(1-3*g-2*h)*z^2

theorem factor_channels (g h x y z : Rat)
    (hs : (1+g)*(x+y)=2*g) (hp : (1+g)*(x*y)=h-1+g) :
    laurent g h z=(-(1+g))*(z^2-2*x*z+1)*(z^2-2*y*z+1) := by
  dsimp [laurent]
  have hs1 := congrArg (fun q : Rat => q*(2*(z^3+z))) hs
  have hp1 := congrArg (fun q : Rat => q*(4*z^2)) hp
  grind

def symb (g x : Rat) : Rat := 1-g+2*g*x-(1+g)*x^2
theorem common_value (g x y : Rat) :
    symb g x-symb g y=(x-y)*(2*g-(1+g)*(x+y)) := by
  dsimp [symb];grind
theorem near_zero_ends (g x : Rat) :
    symb g x=(1-x)*(1-g+(1+g)*x) := by dsimp [symb];grind
theorem velocity_square (g x : Rat) :
    (1-x^2)*(2*g-2*(1+g)*x)^2
    =4*(1-x)*(1+x)*(g-(1+g)*x)^2 := by grind
theorem measured_regular_thresholds :
    let g : Rat := (19/80)^2
    0<g ∧ g < 1/(4*(1+g)) := by decide +kernel
end LQG.Phenomenology.ThiemannGenericDensityChannels
#print axioms LQG.Phenomenology.ThiemannGenericDensityChannels.factor_channels
