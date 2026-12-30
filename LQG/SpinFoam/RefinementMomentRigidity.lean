import Lean
namespace LQG.SpinFoam.RefinementMomentRigidity
open Lean.Grind
variable {K : Type} [CommRing K]

def mass : List (K × K) → K
 | [] => 0
 | (w,_)::t => w+mass t
def first : List (K × K) → K
 | [] => 0
 | (w,x)::t => w*x+first t
def second : List (K × K) → K
 | [] => 0
 | (w,x)::t => w*x^2+second t
def centered (x : K) : List (K × K) → K
 | [] => 0
 | (v,y)::t => v*(x-y)^2+centered x t
def pairVariance : List (K × K) → K
 | [] => 0
 | (w,x)::t => w*centered x t+pairVariance t

theorem centered_eq (x : K) (t : List (K × K)) :
 centered x t=mass t*x^2-2*first t*x+second t := by
 induction t with
 | nil => simp only [mass,first,second,centered] <;> grind only
 | cons p t ih =>
   rcases p with ⟨w,y⟩
   simp only [mass,first,second,centered,ih]
   grind only

/-- The finite Hankel defect is identically a complete sum of squared spectral gaps. -/
theorem hankelVariance (t : List (K × K)) :
 mass t*second t-first t^2=pairVariance t := by
 induction t with
 | nil => simp only [mass,first,second,pairVariance] <;> grind only
 | cons p t ih =>
   rcases p with ⟨w,x⟩
   simp only [mass,first,second,pairVariance,centered_eq]
   rw [← ih]
   grind only

/-- Relative f-vector for the two genuine fillings with t stacked tetrahedra.
Dimensions start at one; neither filling has an interior vertex. -/
theorem relCounts (t : Int) :
 (t+3)-(t-1)=4 ∧ (3*t+3)-(t+2*(t-1))=5 ∧ (2*t+2)-2*t=2 := by omega

#print axioms hankelVariance
#print axioms relCounts
end LQG.SpinFoam.RefinementMomentRigidity
