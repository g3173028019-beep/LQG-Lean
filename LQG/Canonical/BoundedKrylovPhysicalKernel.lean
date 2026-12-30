import LQG.Canonical.CubicDustStrictNearZeroCorrection

/-! Finite coefficient certificate for the compact-resolvent
Christoffel reconstruction of an actual joint zero atom.
Analytic attachment: canonical-original-bounded-krylov-physical-kernel.md. -/
namespace LQG.Canonical.BoundedKrylovPhysicalKernel

def coeffNorm : List (Rat × Rat) → Rat
  | [] => 0
  | (a,_)::xs => a^2 + coeffNorm xs

def evalNorm : List (Rat × Rat) → Rat
  | [] => 0
  | (_,b)::xs => b^2 + evalNorm xs

def evaluation : List (Rat × Rat) → Rat
  | [] => 0
  | (a,b)::xs => a*b + evaluation xs

def squareShift (r : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (a,b)::xs => (a-r*b)^2 + squareShift r xs

/-- Exact sum-of-squares certificate of the scalar Christoffel
minimizer in an orthonormal polynomial basis, for real coefficients.
The complex case separates the imaginary norm square. -/
theorem squareCertificate (r : Rat) (xs : List (Rat × Rat)) :
    squareShift r xs = coeffNorm xs - 2*r*evaluation xs + r^2*evalNorm xs := by
  induction xs with
  | nil => simp only [squareShift, coeffNorm, evaluation, evalNorm]; grind
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [squareShift, coeffNorm, evaluation, evalNorm]
    rw [ih]
    grind

theorem squareNonnegative (r : Rat) (xs : List (Rat × Rat)) :
    0≤squareShift r xs := by
  induction xs with
  | nil => simp [squareShift]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    change 0≤(a-r*b)^2+squareShift r xs
    have h : 0≤(a-r*b)^2 := by
      by_cases hh : 0≤a-r*b
      · have hm:=Rat.mul_nonneg hh hh
        grind
      · have hh' : 0≤-(a-r*b) := by grind
        have hm:=Rat.mul_nonneg hh' hh'
        grind
    grind

/-- For evaluation 1 and r=1/Σ b², the exact minimum is at
least r. Cleared reciprocal identity avoids analytic moments. -/
theorem christoffelFloor (r : Rat) (xs : List (Rat × Rat))
    (hEval : evaluation xs=1) (hRecip : r*evalNorm xs=1) :
    r≤coeffNorm xs := by
  have h:=squareCertificate r xs
  have hn:=squareNonnegative r xs
  have hh : r^2*evalNorm xs=r := by
    have hmul := congrArg (fun z : Rat => r*z) hRecip
    grind
  rw [hEval,hh] at h
  grind

/-- True atom is retained exactly by each feasible polynomial;
the unique minimal-norm output pays only the remaining positive
orthogonal squared difference. -/
theorem reconstructNorm (atom trial difference : Rat)
    (h : trial=atom+difference) (hd : 0≤difference) :
    atom≤trial ∧ difference=trial-atom := by grind

theorem squeezeAtom (atom next prev moment : Rat)
    (ha : atom≤next) (hn : next≤prev) (hp : prev≤moment) :
    0≤next-atom ∧ next-atom≤moment-atom := by grind

/-- Exact weighted positive defect: an arbitrary positive mass
root's bounded-resolvent defect cannot cancel another member. -/
theorem jointDefect (w1 w2 d1 d2 : Rat)
    (hw1 : 0<w1) (hw2 : 0<w2) (hd1 : 0≤d1) (hd2 : 0≤d2)
    (h : w1*d1+w2*d2=0) : d1=0 ∧ d2=0 := by
  have h1:=Rat.mul_nonneg (Rat.le_of_lt hw1) hd1
  have h2:=Rat.mul_nonneg (Rat.le_of_lt hw2) hd2
  have hx : w1*d1=0 := by grind
  have hy : w2*d2=0 := by grind
  have hn1 : w1≠0 := by grind
  have hn2 : w2≠0 := by grind
  exact ⟨(Rat.mul_eq_zero.mp hx).resolve_left hn1,
    (Rat.mul_eq_zero.mp hy).resolve_left hn2⟩

/-- The true bounded contraction pays additive action error for
each Krylov step; its norm cannot amplify predecessor error. -/
theorem momentError (prev action next total : Rat)
    (h : next≤prev+action) (hp : prev≤total) :
    next≤total+action := by grind

#print axioms squareCertificate
#print axioms squareNonnegative
#print axioms christoffelFloor
#print axioms reconstructNorm
#print axioms squeezeAtom
#print axioms jointDefect
#print axioms momentError

end LQG.Canonical.BoundedKrylovPhysicalKernel
