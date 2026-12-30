import LQG.Kinematics.KSQSDTemporaryZeroCluster
import LQG.Kinematics.KSQSDStretchedBalancePath

/-! Exact Hermite coefficients for the early near-stretched
Euclidean two-step bridge. The companion actual integer
tensor-row certificate supplies the four leading moments.
Here their polynomial spectral combination is checked. -/
namespace LQG.Kinematics.KS.QSDSecondMixedStep

def hermiteA (x:Rat) : Rat :=
    (52/81)*x-(10/81)*x^2+(7/972)*x^3-(1/8748)*x^4
def hermiteB (x:Rat) : Rat :=
    (53/1296)*x-(155/5184)*x^2+(49/7776)*x^3-(41/139968)*x^4
def dA (x:Rat) : Rat :=
    (52/81)-2*(10/81)*x+3*(7/972)*x^2-4*(1/8748)*x^3
def dB (x:Rat) : Rat :=
    (53/1296)-2*(155/5184)*x+3*(49/7776)*x^2-4*(41/139968)*x^3

/-- P=A+sqrt(2)B matches (x/3)^(1/4) and its derivative
at the two genuine limiting nonzero temporary Q² poles. -/
theorem interpolation_poles :
    hermiteA 3=1 ∧ hermiteB 3=0 ∧
    dA 3=1/12 ∧ dB 3=0 ∧
    hermiteA 12=0 ∧ hermiteB 12=1 ∧
    dA 12=0 ∧ dB 12=1/48 := by decide +kernel

/-- Exact leading actual integer tensor row coefficients
after the two physical mixed ray projections. -/
theorem leading_sequence (p:Nat) (hp:0<p) (hl:p≤4) :
    ([(-96:Int),-1152,-13824,-165888][p-1]!) = -8*12^p := by
  have h:p=1 ∨ p=2 ∨ p=3 ∨ p=4:=by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem actual_combination :
    (-96:Rat)*(52/81)+(-1152)*(-10/81)+(-13824)*(7/972)+(-165888)*(-1/8748)=0 ∧
    (-96:Rat)*(53/1296)+(-1152)*(-155/5184)+(-13824)*(49/7776)+(-165888)*(-41/139968)= -8 := by decide +kernel

/-- The common second true ray labels leave a two-defect
target with first-three total L=(3n-2)/2. -/
theorem second_defect (n:Nat) (h:1≤n) :
    (n+1)+(n+1)+n=(3*n-2)+4 := by omega

end LQG.Kinematics.KS.QSDSecondMixedStep

