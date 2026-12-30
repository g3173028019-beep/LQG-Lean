import Std
/-! Exact two inputs for the mixed physical area-band enumeration:
small total positive colours remove the level wall on all disjoint
subwords, and an arbitrary SU(2) colour's doubled magnetic second
moment is its true Casimir divided by three. -/
namespace LQG.Phenomenology.HorizonMixedAreaEnsemble
open Std Lean.Grind
def levelOK (k a b c : Nat) : Prop := c ≤ 2*k-(a+b)
theorem whole_window (a b c i j s k:Nat) (hp:a≤i) (hq:b≤j)
    (hij:i+j≤s) (hs:s≤k) (hc:c≤a+b) : levelOK k a b c := by
  dsimp [levelOK];omega

/-- Sum of m² for m=−j,−j+2,...,j. Adjoining the two endpoint
weights changes the sum by 2(j+2)²; this recurrence works for odd
and even colour separately and includes the neutral word. -/
def squareWeight : Nat → Int
  | 0 => 0
  | 1 => 2
  | n+2 => squareWeight n + 2*((n:Int)+2)^2

theorem variance : (n:Nat) → 3*squareWeight n=(n:Int)*((n:Int)+1)*((n:Int)+2)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    have h:=variance n
    have hc : ((n+2:Nat):Int)=(n:Int)+2 := by omega
    rw [squareWeight, hc]
    grind

variable {R : Type} [CommRing R]
/-- A quarter of four independent equal-width isotropic blocks loses
one fourth of its component variance under the global closure. -/
theorem bridge_covariances (a b c d:R) (h:a+b+c+d=0) :
    4*a=(a-b)+(a-c)+(a-d) := by grind
end LQG.Phenomenology.HorizonMixedAreaEnsemble
#print axioms LQG.Phenomenology.HorizonMixedAreaEnsemble.variance
