import Lean

/- At the collinear threshold, this leaf checks the signed area-charge
   and common-boost algebra, not the noncompact EPRL integral. -/
namespace LQG.SpinFoam.CollinearResetSieve
open Lean.Grind

variable {K : Type} [CommRing K]

/-- Oriented triangular edge-star charge, with the opposite face subtracted. -/
def star (a b c : K) := a + b - c

/-- On a saturated side tetra, the new-old difference is the sum of
    the two genuine incident radial face spins.  No continuum length
    or Regge reconstruction enters this exact inverse transform. -/
theorem starStep (a b c x y z : K) :
    star (a+x+y) (b+x+z) (c+y+z) = star a b c + 2*x := by
  unfold star
  grind only

theorem starEdge (a b c : K) :
    star a b c + star a c b = 2*a := by
  unfold star
  grind only

/-- Clearing the boost normalization, with C=cosh(nu), T=sinh(nu)
    and D=h*C-S*T.  The new-old area increment points along the
    measured vector S*a+h*sign*b. -/
theorem normalizedIncrement (h S C T a b sign D y : K)
    (den : D=h*C-S*T) (boost : D*y=h*(a*C+sign*b*T)) :
    D*(y-a)=(S*a+h*sign*b)*T := by grind only

/-- For the lone minority sign, a fixed area would imply the wrong
    (weakly superadditive) transverse Gram identity. -/
theorem isolatedSquare (h a b c p q t : K)
    (close : h= -(p+q+t)) (fixed : (a+b-c)*c=h*t) :
    c*c-t*t = (a*c+p*t)+(b*c+q*t) := by grind only

/-- Clearing the first/last positive budgets on each chosen vertex. -/
theorem splitBudget (h p q : K) : (h-p)+(q-h)=q-p := by grind only

/-- Two layers whose genuine radial budgets are single-vertex cannot
    supply strictly positive total spin on all three vertices. -/
theorem twoSingletonsMiss : ∀ i j : Fin 3, ∃ v : Fin 3, v ≠ i ∧ v ≠ j := by decide

/-- The signed star projection is linear, so its three measured
    boost slopes follow from the three actual edge-area slopes. -/
theorem starProject (a b c H S i j k : K) :
    star (H*i+S*a) (H*j+S*b) (H*k+S*c) =
      H*star i j k+S*star a b c := by
  unfold star
  grind only

/-- Two specified radial totals cannot both be filled by one
    common-boost step if its measured minor is nonzero. -/
theorem separateSlopes (r t X Y z : K) (h : r=z*X) (g : t=z*Y)
    (sep : r*Y≠t*X) : False := by
  apply sep
  grind only

#print axioms starStep
#print axioms isolatedSquare
#print axioms separateSlopes
end LQG.SpinFoam.CollinearResetSieve
