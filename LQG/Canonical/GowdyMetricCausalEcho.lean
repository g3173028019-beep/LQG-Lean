import Std

/-! Exact polynomial kernels of the state-independent four-pulse echo of a
marked Gowdy length. Distributional propagation and field reconstruction
belong to the accompanying analysis. No divergent point Weyl is defined. -/
namespace LQG.Canonical.GowdyMetricCausalEcho

def zNum (t s r : Rat) : Rat := t^2+s^2-r^2
def dtNum (t s r : Rat) : Rat := t^2-s^2+r^2

/-- Clearing the common denominator in z_t²−z_r²=(z²−1)/t². -/
theorem characteristicNorm (t s r : Rat) :
    (dtNum t s r)^2-(2*t*r)^2=(zNum t s r)^2-(2*t*s)^2 := by
  unfold dtNum zNum
  grind

/-- The trace of the characteristic Hessian and both moving cone faces.
The tangential derivative of the boundary value vanishes. -/
theorem characteristicTrace (t s r : Rat) :
    (s^2-r^2)+t^2=zNum t s r ∧
    zNum t s (t-s)=2*t*s ∧ zNum t s (s-t)=2*t*s ∧
    dtNum t s (t-s)-2*t*(t-s)=0 := by
  unfold zNum dtNum
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

def legendreCoeff : Nat → Rat
  | 0 => 1
  | n+1 => -((2*(n:Rat)+1)^2)*legendreCoeff n/(8*((n:Rat)+1)^2)

/-- Regular degree −1/2 solution at the front, including its first
tail derivatives. The killed mean mode is instead spatially constant. -/
theorem frontCoefficients :
    legendreCoeff 0=1 ∧ legendreCoeff 1= -1/8 ∧
    legendreCoeff 2=9/256 ∧ legendreCoeff 3= -25/2048 := by decide +kernel

structure Pulse where
  q : Rat
  p : Rat
  phase : Rat

def compose (a b : Pulse) : Pulse :=
  ⟨a.q+b.q,a.p+b.p,a.phase+b.phase+a.p*b.q⟩
def undo (a : Pulse) : Pulse := ⟨-a.q,-a.p,-a.phase+a.q*a.p⟩
def loop (a b : Pulse) : Pulse := compose (compose (compose a b) (undo a)) (undo b)

/-- Closed four-pulse geometry operation: no leftover displacement,
only the symplectic causal phase. Arbitrary individual phases cancel. -/
theorem closePulse (a b : Pulse) :
    (loop a b).q=0 ∧ (loop a b).p=0 ∧
    (loop a b).phase=a.p*b.q-b.p*a.q := by
  cases a
  cases b
  simp only [loop, compose, undo]
  constructor
  · grind
  constructor <;> grind

theorem neutralMeanKill (f₁ f₂ g z : Rat) :
    ((f₁-f₂)*g)*z=f₁*g*z-f₂*g*z := by grind

#print axioms characteristicNorm
#print axioms closePulse
end LQG.Canonical.GowdyMetricCausalEcho
