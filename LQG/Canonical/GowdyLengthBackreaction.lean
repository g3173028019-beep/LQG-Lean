import Std

/-! Occupation kernels for the reduced Einstein backreaction of a compactly
averaged positive Killing-length pulse. Infinite-mode bounds and the common
random history are analytic; this leaf has only finite exact identities. -/
namespace LQG.Canonical.GowdyLengthBackreaction

/-- Two chiral occupations of a genuine angular mode. The vacuum term
in [a₊a₋,a₊†a₋†] must be included even above the preparation cutoff. -/
theorem pairCommutator (n m : Rat) : (n+1)*(m+1)-n*m=n+m+1 := by grind

/-- Rotation projection keeps equality of chiral angular momenta, so
the positive Hamiltonian counts twice their common weight. -/
theorem zeroMomentumEnergy (p m : Nat) (h : p=m) : p+m=2*p := by omega

/-- Annihilating an opposite-chirality pair changes neither projection
grade nor the ability of that monomial to pass the angular projector. -/
theorem oppositePairShift (p m n : Int) : (p+n)-(m+n)=p-m := by omega

/-- Exact canonical change from two real Fourier coefficients to the
opposite chiral product. Real and imaginary parts are separated to
avoid a black-box change of variables. -/
theorem oppositeProduct (x y u v : Rat) :
    (x-v)*(x+v)-(y+u)*(y-u)=x^2-y^2+u^2-v^2 ∧
    (x-v)*(y-u)+(x+v)*(y+u)=2*x*y+2*u*v := by
  constructor <;> grind

/-- The same spectral slope, not a freshly sampled variable at every
clock, yields consistent adjacent changes of the longitudinal log ruler. -/
theorem slopeComposition (s t u z : Rat) :
    (u-s)*z=(t-s)*z+(u-t)*z := by grind

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1)*falling n k

/-- Finite factorial shift behind the tilted Poisson counting law. -/
theorem loweringFactor (n k : Nat) :
    falling (n+1) (k+1)=(n+1)*falling n k := rfl

#print axioms oppositeProduct
#print axioms pairCommutator
end LQG.Canonical.GowdyLengthBackreaction
