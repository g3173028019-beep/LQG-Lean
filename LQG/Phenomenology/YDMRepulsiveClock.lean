import Std

/-! Original integer arm of the Yang–Ding–Ma (mLQC-II) prescription, with
the positive scalar-clock normalization used in Eqs. (39),(44) of
arXiv:2212.12527v1. The printed Eq.(27) is distinguished explicitly.
Finite row identities only; the KL transform and domains are analytical. -/
namespace LQG.Phenomenology.YDMRepulsiveClock
open Std Lean.Grind

def c0 (g : Rat) := 2+3*g/2
def c1 (g : Rat) := -(1+g)
def c2 (g : Rat) := g/4

/-- J² diagonal 3n²/2; L² diagonal -n²/2. Same at n=1,
because the vanished n-1 coefficient has its actual factor zero. -/
theorem diagonal (g n : Rat) :
    (1+g)*(3*n*n/2)+n*n/2=c0 g*n*n := by unfold c0; grind
theorem nearest (g x : Rat) :
    (1+g)*(-x)=c1 g*x := by unfold c1; grind
theorem second (g x : Rat) :
    (1+g)*x/4-x/4=c2 g*x := by unfold c2; grind
theorem symbol (g c : Rat) :
    c0 g+2*c1 g*c+2*c2 g*(2*c*c-1)=(1-c)*(2+g-g*c) := by
  unfold c0 c1 c2; grind
theorem positive_square_symbol (g c : Rat) :
    1-c*c+(1+g)*(1-c)^2=(1-c)*(2+g-g*c) := by grind

/-- Under v=2n the prefactor of the literal Eq.(27) produces this
coefficient -4 relative to the exact positive Eq.(39) operator. -/
theorem literal_mismatch (g : Rat) :
    -g=(-4)*c2 g ∧ 4*(1+g)=(-4)*c1 g ∧ -(8+6*g)=(-4)*c0 g := by
  unfold c0 c1 c2; constructor
  · grind
  constructor <;> grind

/-- Positive sign gives the double unit root and the physical decay/growth
quadratic; reversing the sign changes positive frequency, not these roots. -/
theorem recurrence_symbol (g z : Rat) :
    g*z^4-4*(1+g)*z^3+2*(4+3*g)*z^2-4*(1+g)*z+g
      =(z-1)^2*(g*z^2-(4+2*g)*z+g) := by grind

/-- Gamma scaling is an exact affine conjugacy in the integer chart. -/
theorem affine_energy (r A k j : Rat) (h : r*r=A) :
    k*k+(r*j)^2=k*k+A*j*j := by grind
theorem effective_volume (u g A : Rat) (h : A=1+g) :
    1-u*u+A*u*u=1+g*u*u := by grind

end LQG.Phenomenology.YDMRepulsiveClock
#print axioms LQG.Phenomenology.YDMRepulsiveClock.literal_mismatch
#print axioms LQG.Phenomenology.YDMRepulsiveClock.recurrence_symbol
