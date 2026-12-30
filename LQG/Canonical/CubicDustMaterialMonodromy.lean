import Std

namespace LQG.Canonical.CubicDustMaterialMonodromy

def flip (i a : Nat) : Int := if i=a then -1 else 1
def pairSign (i a b : Nat) := flip i a * flip i b

/-- Independent continuation around the simple i and j walls projects
out exactly their unordered pair. This finite proof does not assume
independence of the differentials of every primitive in the graph. -/
theorem isolatePair (i j a b : Nat) (hij : i≠j) (hab : a≠b) :
    (1-pairSign i a b)*(1-pairSign j a b) =
      if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 4 else 0 := by
  by_cases h₁ : i=a <;> by_cases h₂ : i=b <;>
    by_cases h₃ : j=a <;> by_cases h₄ : j=b <;>
    simp_all [pairSign, flip]

/-- A proper π rotation around x changes only the transverse component
signs. Any conserved weight invariant under both physical interaction
steps must already be periodic along the pure 2 d_x axis. -/
theorem halfTurnStep (f : Int → Int → Int → Rat) (x y z : Int)
    (d : ∀ a b c, f (a+x) (b+y) (c+z)=f a b c)
    (rot : ∀ a b c, f (a+x) (b-y) (c-z)=f a b c)
    (a b c : Int) : f (a+2*x) b c = f a b c := by
  calc
    f (a+2*x) b c = f ((a+x)+x) ((b+y)-y) ((c+z)-z) := by
      congr 1 <;> omega
    _ = f (a+x) (b+y) (c+z) := rot _ _ _
    _ = f a b c := d _ _ _

/-- On a dyadic torus an odd longitudinal displacement gives genuine
even translations; after those, any nonzero parity displacement pairs
the eight remaining parity cells into exactly four classes. -/
theorem parityPairCount :
    ((List.range 7).map (fun d =>
      ((List.range 8).filter (fun a => a < a ^^^ (d+1))).length)) =
      [4,4,4,4,4,4,4] := by decide

theorem stencilOdd (m : Nat) (h : m≤10) (odd : m%2=1) :
    m=1 ∨ m=3 ∨ m=5 ∨ m=7 ∨ m=9 := by omega

end LQG.Canonical.CubicDustMaterialMonodromy
