import Lean

namespace ComparableLowShellSchur

/-- The two half-lines of the doubled-spin dimension lattice have no repeated
distance from the fixed radial dimension. -/
theorem right_gap_injective {r a b : Nat} (ha : r ≤ a) (hb : r ≤ b)
    (h : a - r = b - r) : a = b := by omega

theorem left_gap_injective {r a b : Nat} (ha : a ≤ r) (hb : b ≤ r)
    (h : r - a = r - b) : a = b := by omega

/-- A genuine distance interval of q successive positive integer gaps has at
most q distinct dimensions on either half-line. This supplies the uniform
translated dyadic shell count used in the analytic Schur sum. -/
theorem right_shell_width {r lo hi a b : Nat} (ha : r ≤ a) (hb : r ≤ b)
    (haa : lo ≤ a - r) (hab : a - r < hi)
    (hba : lo ≤ b - r) (hbb : b - r < hi) :
    a < b + (hi-lo) ∧ b < a + (hi-lo) := by omega

theorem left_shell_width {r lo hi a b : Nat} (ha : a ≤ r) (hb : b ≤ r)
    (haa : lo ≤ r - a) (hab : r - a < hi)
    (hba : lo ≤ r - b) (hbb : r - b < hi) :
    a < b + (hi-lo) ∧ b < a + (hi-lo) := by omega

/-- The exponents of the fixed-radial scalar block row and column sums, in
half-power units, with the small epsilon losses suppressed. The initial and
terminal endpoint roles are distinct. -/
inductive Role | ordinary | initial | terminal

def rowPowers : Role → Int × Int
  | .ordinary => (-2,0)
  | .initial => (-2,0)
  | .terminal => (-1,-1)

def columnPowers : Role → Int × Int
  | .ordinary => (0,-2)
  | .initial => (-1,-1)
  | .terminal => (0,-2)

/-- Fourth-power integer exponents after taking the square root of the
product of the row and column bounds. -/
def schurPowers (e : Role) : Int × Int :=
  ((rowPowers e).1+(columnPowers e).1,
   (rowPowers e).2+(columnPowers e).2)

theorem schur_roles :
    schurPowers .ordinary = (-2,-2) ∧
    schurPowers .initial = (-3,-1) ∧
    schurPowers .terminal = (-1,-3) := by decide

theorem comparable_each_edge (r : Role) :
    (schurPowers r).1 + (schurPowers r).2 = -4 := by cases r <;> decide

/-- There are 24 physical unmatched edges and fourteen radial colors, each
with one actual weight and one summation variable. Once the endpoint gap
averages are included, the full equal-scale Schur shell still has exponent
four, prior to further genuine angle/radial suppression. -/
theorem full_shell_balance :
    (24 : Int) * (-4) + 14 * 4 + 14 * 4 = 4 * 4 := by decide

#print axioms left_shell_width
#print axioms right_shell_width
#print axioms comparable_each_edge
#print axioms full_shell_balance
end ComparableLowShellSchur
