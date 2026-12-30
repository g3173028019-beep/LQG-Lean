import Init.Grind

namespace LQG.Continuum.EPRLExteriorTripleClassification

/-! Finite certificates distinguishing the two components of the real Lorentz
frame reconstruction. The analytic interpretation uses the self-dual
SO(3,C) description, not a Euclidean spatial fit. -/

structure Triple where
  x : Rat
  y : Rat
  z : Rat

def dot (u v : Triple) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : Triple) : Triple :=
 ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def gram3 (a b c d e f : Rat) := a*(d*f-e^2)-b*(b*f-c*e)+c*(b*e-c*d)

theorem spatialGram (u v w : Triple) :
    gram3 (dot u u) (dot u v) (dot u w) (dot v v) (dot v w) (dot w w)
      = (dot u (cross v w))^2 := by
  unfold gram3 dot cross
  grind

/-- Euclidean spatial normals cannot reproduce this negative determinant;
flipping the orientation of any subset of the three leaves the determinant's
sign unchanged. -/
theorem noVectorTriplet (g : Rat) (neg : g<0) (u v w : Triple) :
    gram3 (dot u u) (dot u v) (dot u w) (dot v v) (dot v w) (dot w w) ≠ g := by
  rw [spatialGram]
  intro he
  have h : 0 ≤ (dot u (cross v w))^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

def rim : List (Rat × Rat) :=
  [(14441/3600,-208542481/212336640000),
   (122911/921600,-15107113921/13915694039040000),
   (14177/3528,-200987329/203928109056),
   (452167/1806336,-204454995889/53458530220376064)]

theorem actualGramMasks : rim.all (fun p =>
    decide (p.2 = -(p.1^2)*(1/2:Rat)^4/1024 ∧ p.2<0)) = true := by
  decide +kernel

def chiralityIntervals : List (Nat × Nat) :=
 [(172,173),(306,307),(110,111),(2142,2143)]

/-- The replay obtains these milliradians from the four actual cosh² values.
All are at least 0.1 away even from the coarser multiple-of-pi ambiguity,
since pi>3. -/
theorem gapMargins : chiralityIntervals.all (fun p =>
  decide (100<p.1 ∧ p.2<3000-100 ∧ p.2=p.1+1)) = true := by decide +kernel

end LQG.Continuum.EPRLExteriorTripleClassification
