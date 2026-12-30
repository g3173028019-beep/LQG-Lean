import Std
namespace LQG.Canonical.CubicDustAnalyticFlux
abbrev Pair := Rat × Rat
/-- One oriented cell of exact discrete integration by parts. -/
def work (p q : Pair) : Rat :=
  (q.1-p.1)*p.2 + q.1*(q.2-p.2)
def net (p : Pair) : List Pair → Rat
  | [] => 0
  | q::r => work p q + net q r
def tip (p : Pair) : List Pair → Pair
  | [] => p
  | q::r => tip q r
theorem telescope (p : Pair) (r : List Pair) :
    net p r=(tip p r).1*(tip p r).2-p.1*p.2 := by
  induction r generalizing p with
  | nil => simp [net,tip] <;> grind
  | cons q r ih =>
    simp only [net,tip]
    rw [ih q]
    unfold work
    grind
theorem cyclic_ibp (p : Pair) (r : List Pair) :
    net p r + work (tip p r) p=0 := by
  rw [telescope]
  unfold work
  grind
/-- A factor of mesh spacing in the genuine volume derivative converts
a divided difference into a bounded shift, even at Nyquist. -/
theorem removable (mu da x0 x1 b c : Rat) (cell : mu*da=x1-x0) :
    (b+mu*c)*da=b*da+c*(x1-x0) := by rw [←cell]; grind
theorem affine_slope (j g a k c b : Rat) :
    (a*(j+g)+k)-(a*j+k)=a*g ∧
    (c*a+b)*g=c*(a*g)+b*g := by grind
end LQG.Canonical.CubicDustAnalyticFlux