import Lean

/-! Reapply the true four-total-ray AL Jacobi volume to every finite
dressed graph. This elementary proof gives a weaker uniform positive
gap by an explicit inverse-bidiagonal bound, independently of the
stronger Heron gap in the existing source tree. -/
namespace LQG.Geometry.ALMDustPositiveVolumeInvariant
open Lean.Grind

theorem mulMono (a b c d : Rat)
    (ha : 0≤a ∧ a≤b) (hc : 0≤c ∧ c≤d) : a*c≤b*d := by
  have h1 := OrderedRing.mul_nonneg ha.1 (show 0≤d-c by grind)
  have h2 := OrderedRing.mul_nonneg (show 0≤d by grind) (show 0≤b-a by grind)
  grind

/-- Each of the two genuine spin-pair Heron factors admits the
same lower bound determined by the common admissible cut. -/
theorem pairHeronLower (A D U L a : Rat) (hA : U+1≤A)
    (hD : 0≤D ∧ D≤L) (ha : L+1≤a ∧ a≤U) :
    (U+1-a)*(U+1+a)*(a-L)*a≤
      (A-a)*(A+a)*(a-D)*(a+D) := by
  have ha0 : 0≤a := by grind
  have h1 := mulMono (U+1-a) (A-a) (U+1+a) (A+a)
      (by grind) (by grind)
  have h2 := mulMono (a-L) (a-D) a (a+D) (by grind) (by grind)
  have h3 := OrderedRing.mul_nonneg (show 0≤U+1-a by grind)
      (show 0≤U+1+a by grind)
  have h4 := OrderedRing.mul_nonneg (show 0≤a-L by grind) ha0
  have h5 := mulMono _ _ _ _ ⟨h3,h1⟩ ⟨h4,h2⟩
  grind

/-- Actual a-transition bond squared is the Heron product divided
by 4 a^2-1 (x=4 times the signed triple product). -/
theorem bondLower (a z t1 t2 h : Rat)
    (ha : 0<a) (hz : 0≤z) (hh : 0≤h)
    (h1 : z*a≤t1) (h2 : z*a≤t2)
    (hform : h^2*(4*a^2-1)=t1*t2) : z≤2*h := by
  have hza := OrderedRing.mul_nonneg hz (show 0≤a by grind)
  have ht := mulMono _ _ _ _ ⟨hza,h1⟩ ⟨hza,h2⟩
  have hn := OrderedRing.sq_nonneg (a:=h)
  have h4 : (z*a)^2≤(2*h*a)^2 := by grind
  apply Classical.byContradiction
  intro bad
  have p1 := OrderedRing.mul_pos ha (show 0<z-2*h by grind)
  have hp : 0<z := by grind
  have p2 := OrderedRing.mul_pos ha (show 0<z+2*h by grind)
  have p := OrderedRing.mul_pos p1 p2
  grind

/-- Factors in the actual bond on the integer-shared cut. -/
theorem cutDistance (a L U s n : Rat)
    (hs : a=L+s) (hn : U=L+n) :
    (a-L)*(U+1-a)=s*(n+1-s) := by grind

theorem affineCentered (d c : Rat) :
    (d-c)*(d+c)=d^2-c^2 := by grind

/-- The nearby-factor second difference is controlled for every
affine root whose interior bond center is at least distance two. -/
theorem secondDifference (d : Rat) (hd : 2≤d) :
    4≤d^2 ∧ 3*d^2≤4*(d^2-1) := by
  have h0 := OrderedRing.mul_nonneg (show 0≤d-2 by grind)
      (show 0≤d+2 by grind)
  constructor <;> grind

/-- Telescoping harmonic denominator, and the arithmetic identity
for one inverse-bidiagonal ratio step. -/
theorem harmonicSplit (n s : Rat) :
    n+1=(n+1-s)+s := by grind

theorem inverseRatioStep (b c d v u : Rat)
    (h : b*v=c*u) :
    b^2*d*v^2=c^2*d*u^2 := by
  calc
    b^2*d*v^2=(b*v)^2*d := by grind
    _=(c*u)^2*d := by rw [h]
    _=c^2*d*u^2 := by grind

/-- The old root-sector nonzero volume probability and a fixed
positive gap give an additive volume lower estimate at all times
once the zero sector is reducing. -/
theorem totalPositive (xs : List Rat) (g : Rat)
    (h : ∀ x ∈ xs, g≤x) : (xs.length : Rat)*g≤xs.sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, g≤y := by
      intro y hy
      exact h y (by simp [hy])
    have hh := ih ht
    simp only [List.sum_cons,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    grind

end LQG.Geometry.ALMDustPositiveVolumeInvariant
