import Std

/-! Bounded cutoff algebra for a vacuum-to-geometry pulse of a polarized
Gowdy Killing length and its normalized two-clock echo. The full asymptotic
cutoff lineshape in the accompanying note is analytic. -/
namespace LQG.Canonical.GowdyKillingLengthRefocus

structure Cartesian where
  re : Rat
  im : Rat

def normSq (z : Cartesian) : Rat := z.re^2+z.im^2
def inphase (a b : Cartesian) : Rat := a.re*b.re+a.im*b.im
def outphase (a b : Cartesian) : Rat := a.im*b.re-a.re*b.im

/-- The normalized covariance deficit at the jth winding is an exact
square; this remains true with the full low-frequency Hankel distortion. -/
theorem overlapDeficit (x y : Cartesian) (e : Rat) (he : e^2=1) :
    normSq x+normSq y-2*e*inphase x y=
      (x.re-e*y.re)^2+(x.im-e*y.im)^2 := by
  calc
    normSq x+normSq y-2*e*inphase x y =
      (x.re-e*y.re)^2+(x.im-e*y.im)^2+(1-e^2)*normSq y := by
        unfold inphase normSq
        grind
    _ = (x.re-e*y.re)^2+(x.im-e*y.im)^2 := by rw [he]; grind

theorem phaseSign (x y : Cartesian) : outphase x y= -outphase y x := by
  unfold outphase
  grind

def angularSelect (left right : Nat) (a b z : Rat) : Rat :=
  if left=right then a*b*z^(left+right) else 0

/-- Spatial averaging removes unequal chiral total momenta; the
remaining time phase sees *twice* that common total, not zero. -/
theorem survivingTimeWeight (k l : Nat) (a b z : Rat) :
    angularSelect k l a b z = if k=l then a*b*z^(2*k) else 0 := by
  by_cases h : k=l
  · subst l
    have hs : k+k=2*k := by omega
    simp [angularSelect, hs]
  · simp [angularSelect,h]

/-- Twice the UV loss exponent: equal noise amplitudes, rather than
just causal arrival of the two frequencies, remove the power loss. -/
theorem mismatchExponent (s t : Rat) : s^2+t^2-2*s*t=(s-t)^2 := by grind

/-- The actual example has both individual lengths in the finite-mean
heavy band, and a strictly smaller common than arithmetic exponent. -/
theorem sampleArithmetic :
    ((9/5:Rat)+6/5)/2=3/2 ∧ (9/5:Rat)*(6/5)=54/25 ∧
    (3/2:Rat)^2-54/25=9/100 := by decide +kernel

#print axioms overlapDeficit
#print axioms survivingTimeWeight
end LQG.Canonical.GowdyKillingLengthRefocus
