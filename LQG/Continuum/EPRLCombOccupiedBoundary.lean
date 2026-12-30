import Init

/-! Facewise multiset accounting on the actual spatial cut of an EPRL comb.
Choose any Nat test weight on a triangle (in particular the indicator of one
named triangle). Each center has two spine neighbors, a leaf, and a base face.
The outside of the first and last center is unoccupied. A face with two
occupied incident centers belongs to the interior, not the boundary. -/
namespace LQG.Continuum.EPRLCombOccupiedBoundary

structure Cell where
  active : Bool
  left : Nat
  base : Nat
  side : Nat

def keep (s : Bool) (w : Nat) := if s then w else 0

def exposed (s t : Bool) (w : Nat) := keep (s != t) w

def shared (s t : Bool) (w : Nat) := keep (s && t) w

theorem localGlue (s t : Bool) (w : Nat) :
    exposed s t w + 2 * shared s t w = keep s w + keep t w := by
  cases s <;> cases t <;> simp [exposed, shared, keep, Nat.two_mul]

def firstFace : List Cell → Nat → Nat
  | [], last => last
  | c :: _, _ => c.left

def boundary (prev : Bool) : List Cell → Nat → Nat
  | [], last => keep prev last
  | c :: rest, last => exposed prev c.active c.left + keep c.active (c.base + c.side) +
      boundary c.active rest last

def interior (prev : Bool) : List Cell → Nat
  | [] => 0
  | c :: rest => shared prev c.active c.left + interior c.active rest

def tetraIncidences : List Cell → Nat → Nat
  | [], _ => 0
  | c :: rest, last => keep c.active c.left + keep c.active (c.base + c.side) +
      keep c.active (firstFace rest last) + tetraIncidences rest last

private theorem withPrevious (cells : List Cell) (last : Nat) (prev : Bool) :
    boundary prev cells last + 2 * interior prev cells =
      keep prev (firstFace cells last) + tetraIncidences cells last := by
  induction cells generalizing prev with
  | nil => simp [boundary, interior, firstFace, tetraIncidences]
  | cons c r ih =>
    have h := ih c.active
    have he := localGlue prev c.active c.left
    simp only [boundary, interior, firstFace, tetraIncidences, Nat.mul_add] at h ⊢
    omega

/-- Boundary plus twice the internal shared faces is precisely the sum of
all four face incidences over the selected tetrahedra. Valid per named face,
so evaluations by arbitrary real areas follow by ordinary finite linearity. -/
theorem completeCut (cells : List Cell) (last : Nat) :
    boundary false cells last + 2 * interior false cells = tetraIncidences cells last := by
  simpa [keep] using withPrevious cells last false

def exposedBase : List Cell → Nat
  | [] => 0
  | c :: r => keep c.active c.base + exposedBase r

/-- The genuine base face of every occupied tetrahedron survives on the
boundary even if both of its adjacent physical centers are occupied. -/
theorem baseSurvives (cells : List Cell) (last : Nat) (prev : Bool) :
    exposedBase cells ≤ boundary prev cells last := by
  induction cells generalizing prev with
  | nil => simp [exposedBase]
  | cons c r ih =>
    have h := ih c.active
    simp only [boundary, exposedBase]
    cases ha : c.active <;> simp only [ha, keep, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

end LQG.Continuum.EPRLCombOccupiedBoundary
