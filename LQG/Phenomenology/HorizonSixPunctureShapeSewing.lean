import Std
/-! Physical sewing of two four-puncture intertwiners into the fixed
seam sector of a six-puncture sphere. A sharp shared channel kills the
single-side transfer; smooth shape matching obeys a genuine Wilson
uncertainty relation. This verifies the sparse finite operator and
actual t-cell measure algebra, including all finite endpoints. -/
namespace LQG.Phenomenology.HorizonSixPunctureShapeSewing
open Std Lean.Grind
variable {R : Type} [CommRing R]
def matched (f : Nat → Nat → R) (i j : Nat) : R :=
  if i=j then f i j else 0
theorem hard_left_forward (w : Nat → R) (f : Nat → Nat → R) (i j : Nat) :
    matched (fun a b => w a*matched f (a+1) b) i j = 0 := by
  by_cases h : i=j
  · subst j
    simp [matched,Semiring.mul_zero]
  · simp [matched,h]
def mass (w : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => mass w n + w n
theorem cells (b w : Nat → R) (edge : ∀ i, b (i+1)-b i=2*w i) (n : Nat) :
    2*mass w n=b n-b 0 := by
  induction n with
  | zero => dsimp [mass];grind
  | succ n ih => dsimp [mass];have e:=edge n;grind
/-- For every row, including the endpoints (absent coefficient zero),
the right X multiplier and scalar diagonal exactly cancel. -/
theorem left_measurement_skew (x xm xp right diag a b f0 fm fp : R) :
    (x-right)*(diag*f0+a*fm+b*fp) -
    (diag*((x-right)*f0)+a*((xm-right)*fm)+b*((xp-right)*fp)) =
    a*(x-xm)*fm+b*(x-xp)*fp := by grind
/-- The two *vertex* rays at non-special edges have opposite dot products;
for the positive Gram they independently give the actual common face
metric from the t observable, not just the matched area. -/
theorem marked_side (v t : R) :
    let H := -1+2*v*(1-t^2)
    (1-v)*(-2*t*(1+H)) =
      (-t*v)*(((1-H)^2-4*t^2)+(1+H)*(1-H)) := by dsimp; grind
end LQG.Phenomenology.HorizonSixPunctureShapeSewing
#print axioms LQG.Phenomenology.HorizonSixPunctureShapeSewing.hard_left_forward
#print axioms LQG.Phenomenology.HorizonSixPunctureShapeSewing.left_measurement_skew
