import Init.Grind

/-! Polynomial bookkeeping for the full-dimensional EPRL flat-placement
normal inverse. The actual geometric proof uses bounded local normal
gap, face holonomy defects and path filling in the physical box.
No sparse constant-gap assumption is made on the acoustic sector. -/
namespace LQG.Continuum.EPRLBoxPolynomialInverse

abbrev Q := Rat

/-- A loop filled by elementary hinge cycles accumulates at most
one error envelope per cell (componentwise). -/
def width : List Q → Q → Q
 | [],_=>0
 | _::t,d=>d+width t d
theorem signedCycleBudget (xs : List Q) (d : Q)
 (h : ∀ x∈xs, -d≤x ∧ x≤d) :
 -(width xs d)≤xs.foldr (·+·) 0 ∧
 xs.foldr (·+·) 0≤width xs d := by
 induction xs with
 | nil => simp [width]
 | cons a t ih =>
   have ha:=h a (by simp)
   have ht : ∀ x∈t, -d≤x ∧ x≤d := by
      intro x hx
      exact h x (by simp [hx])
   have hb:=ih ht
   simp only [width,List.foldr_cons]
   grind

theorem dualGridOrders (n : Nat) :
 (48*n^4)*(4*n)=192*n^5 ∧
 n^5*n=n^6 ∧ n^6*n^3=n^9 ∧ n^6*n*n^3=n^10 ∧
 n^10*n^2=n^12 := by grind

/-- The one-half power in distance to the zero loss set is unavoidable
in this simple numerical-range argument. Its square accounts for the
factor two in the final inverse exponent. -/
theorem realLossSquareBudget (a t e : Q)
 (ht : 0≤t) (ha : 0≤a) (h : 1≤a*t) (he:t*t=e) :
 1≤a*a*e := by
 have hz : 0≤a*t-1 := by grind
 have hp := Rat.mul_nonneg hz (show 0≤a*t by grind)
 have hab : 1≤(a*t)*(a*t) := by grind
 have hh : (a*t)*(a*t)=a*a*e := by grind
 rw [←hh]
 exact hab

theorem inverseExponent (n : Nat) : (n^12)^2=n^24 := by grind

end LQG.Continuum.EPRLBoxPolynomialInverse
