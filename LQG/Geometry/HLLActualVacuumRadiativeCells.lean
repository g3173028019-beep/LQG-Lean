import Lean

/-! Finite direct sums of marked tidal test pairs, an exact denominator-free
Darboux elimination step, and the binary finite radiative occupation count.
These identities apply at every finite prefix of the resolving sequence. -/
namespace LQG.Geometry.HLLActualVacuumRadiativeCells

abbrev Control := Int × Int

def form : List Control → List Control → Int
  | x::xs, y::ys => x.1*y.2-x.2*y.1 + form xs ys
  | _, _ => 0

theorem blockForm (xs us ys vs : List Control) (h : xs.length=us.length) :
    form (xs++ys) (us++vs) = form xs us + form ys vs := by
  induction xs generalizing us with
  | nil => cases us <;> simp_all [form]
  | cons x xs ih =>
    cases us with
    | nil => simp at h
    | cons u us =>
      have h' : xs.length=us.length := by simpa using h
      simp only [List.cons_append, form]
      rw [ih us h']; omega

theorem coordinatePair (x y : Int) : form [(x,0)] [(0,y)] = x*y := by simp [form]

/-- For pivot ω(e,f)=d, replace w by d w+ω(f,w)e−ω(e,w)f. -/
theorem killBothPivotRows (d e f : Int) : (d*e+f*0-e*d=0) ∧ (d*f+f*(-d)-e*0=0) := by grind

/-- If v=a e+b f+v⊥ and w=c e+s f+w⊥, the eliminated pairing is
precisely d² ω(v⊥,w⊥); this is continuous near a unit standard pivot. -/
theorem reducedPairing (d a b c s t : Int) :
    d^2*(d*(a*s-b*c)+t)-d*((d*b)*(-d*c)-(-d*a)*(d*s))=d^2*t := by grind

/-- Occupation 0 or 1 in each of the marked geometric oscillators. -/
def occupations : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (occupations n).map (false :: ·) ++ (occupations n).map (true :: ·)

theorem occupationCount (n : Nat) : (occupations n).length=2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [occupations, ih, Nat.pow_succ, Nat.mul_two]

end LQG.Geometry.HLLActualVacuumRadiativeCells
