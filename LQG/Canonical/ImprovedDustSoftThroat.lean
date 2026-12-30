import Std

namespace LQG.Canonical.ImprovedDustSoftThroat

/-- The Dirichlet inverse of the unsandwiched second difference on
1,...,D-1, multiplied by D. Endpoints are kept in the formula. -/
def greenNum (D i j : Int) : Int :=
  if i ≤ j then i*(D-j) else j*(D-i)

theorem greenLe (D i j : Int) (h : i ≤ j) :
    greenNum D i j = i*(D-j) := by simp [greenNum, h]

theorem greenGe (D i j : Int) (h : j ≤ i) :
    greenNum D i j = j*(D-i) := by
  unfold greenNum
  split <;> grind

theorem dirichletEnds (D j : Int) (hj : 0 ≤ j) (hD : j ≤ D) :
    greenNum D 0 j = 0 ∧ greenNum D D j = 0 := by
  constructor
  · rw [greenLe D 0 j hj] <;> simp
  · rw [greenGe D D j hD] <;> simp

/-- Every column, at every interior lattice site, reproduces the
proper source, not just the centered diagonal element. -/
theorem dirichletInverse (D i j : Int) :
    2*greenNum D i j - greenNum D (i-1) j - greenNum D (i+1) j =
      if i=j then D else 0 := by
  by_cases lo : i < j
  · have ne : i ≠ j := by omega
    rw [greenLe D i j (by omega), greenLe D (i-1) j (by omega),
        greenLe D (i+1) j (by omega), if_neg ne] <;> grind
  · by_cases eq0 : i = j
    · subst j
      rw [greenLe D i i (by omega), greenLe D (i-1) i (by omega),
          greenGe D (i+1) i (by omega), if_pos rfl] <;> grind
    · have gt : j < i := by omega
      rw [greenGe D i j (by omega), greenGe D (i-1) j (by omega),
          greenGe D (i+1) j (by omega), if_neg eq0] <;> grind

/-- The two central Dirichlet distances on -N,...,N-1 are N
and N+1. The center inverse times the two-arm capacity is one. -/
theorem twoArmInverse (n : Int) (hn : 0 ≤ n) :
    greenNum (2*n+1) n n = n*(n+1) := by
  rw [greenLe (2*n+1) n n (by omega)] <;> grind

/-- The exact even/odd determinant at the symmetric four-position
dust box includes the original central and exterior bonds. -/
theorem halfOffsetFour (E : Rat) :
    (1-2*E)*(6-2*E)-3 = 4*E^2-14*E+3 ∧
    (3-2*E)*(6-2*E)-3 = 4*E^2-18*E+15 := by
  constructor <;> grind

end LQG.Canonical.ImprovedDustSoftThroat
