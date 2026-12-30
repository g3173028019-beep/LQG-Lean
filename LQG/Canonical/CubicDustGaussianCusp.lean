import Std
namespace LQG.Canonical.CubicDustGaussianCusp

/-- Positive periodic current profile in units of its mean, with s=sin(x). -/
def profile (a s : Rat) := 1+a*s
/-- Its spatial derivative with c=cos(x). -/
def slope (a c : Rat) := a*c
/-- Rescaled signed Gaussian ADM energy coefficient on the limiting Kasner
geometry. Actual signed density equals the small beam amplitude times this
to leading order; it is not itself the exact positive Hamiltonian. -/
def signedCharge (v a s c I : Rat) := profile a s/v-I*slope a c

/-- Sharp global minimizer identity for f/f' on the increasing segment. -/
theorem thresholdSquare (a s c : Rat) (h : s*s+c*c=1) :
    profile a s*profile a s-(1-a*a)*c*c=(s+a)*(s+a) := by
  dsimp [profile]
  have h' : c*c=1-s*s := by grind
  calc
    _ = (1+a*s)*(1+a*s)-(1-a*a)*(c*c) := by grind
    _ = _ := by rw [h']; grind

/-- Positive energy, zero and opposite sign on the very same label as the
transport integral I moves through 10/3. Its derivative is strictly negative. -/
theorem signedWitness :
    signedCharge (2/5) (3/5) (-3/5) (4/5) 3 = 4/25 ∧
    signedCharge (2/5) (3/5) (-3/5) (4/5) (10/3) = 0 ∧
    signedCharge (2/5) (3/5) (-3/5) (4/5) 4 = -8/25 ∧
    slope (3/5) (4/5) = 12/25 := by decide +kernel

/-- A divergence-free total energy does not constrain each energy cell:
at the opposite side of this same periodic beam the sign is still positive. -/
theorem oppositeWitness :
    signedCharge (2/5) (3/5) (3/5) (-4/5) (10/3) = 5 := by
  decide +kernel

/-- The constant-current family crosses the Brown domain with a healthy
2/5 initial speed after contraction of the longitudinal scale to 1/3. -/
theorem contractionWitness :
    (2/5 : Rat)/(1/3)=6/5 ∧ (1 : Rat)-(6/5)^2 < 0 := by
  decide +kernel

#print axioms thresholdSquare
#print axioms signedWitness
end LQG.Canonical.CubicDustGaussianCusp
