import Lean

/-! Exact finite arithmetic for the actual two-plaquette Lorentzian empty-star
matrix element. The accompanying independent rational replay rebuilds all
72 shifted volume matrices from spin permutations and verifies their
annihilators. This leaf verifies the common certified magnitude margins
and the geometric support/counting arithmetic used in the refinement
obstruction; not an axiom of convergence. -/
namespace LQG.Geometry.HLLActualEmptyStarRefinementObstruction
set_option maxRecDepth 8192
def scale : Nat := 100000000
def floors : Array (Nat × Nat) :=
 #[(0,0),(12,186120971),(16,200000000),(28,230032663),
   (32,237841423),(48,263214802),(64,282842712),(76,295259172),
   (80,299069756),(96,313016916),(128,336358566),(144,346410161),
   (160,355655882),(176,364232057),(256,400000000),(384,442672767)]
def rootOK : Bool := floors.all fun p =>
 decide (p.2^4 ≤ p.1*scale^4 ∧ p.1*scale^4 < (p.2+1)^4 ∧ p.2+1 ≤ 5*scale)
theorem allRootFloors : rootOK = true := by decide +kernel

def first : Int := 1395557601108598213448794105622631317551353013
def second : Int := 75981502848221173049732766818995712290027431
def den : Int := 261250000000000000000000000000000000000000
def numerator : Int := 367884775989204846624631718110406757460345111
def denominator : Int := 32656250000000000000000000000000000000000
theorem orderedSumCertificate :
   2*(first+second)*denominator=numerator*den ∧
   11250*denominator < numerator ∧ numerator < 11280*denominator := by
   decide +kernel

/-- Uniform trace/word norm error budget in units of one fourth-root error,
with both orderings, all 6 axis permutations, and the unnormalized target
vector of norm two. -/
def errorBudget : Nat :=
   2*2*12*(240*600*5+600*240*5+600*600)
theorem normErrorBound : errorBudget < scale := by decide +kernel

/-- An equal total area bound forces the normalized occupation count to be
at most O(n^-2); each active edge is counted in at most b fixed-radius
patches. Densities are expressed after clearing denominators. -/
theorem supportDensity (n b active emptyFailures : Nat)
    (h : active ≤ n) (hb : emptyFailures ≤ b*active) :
    emptyFailures ≤ b*n := by
  exact Nat.le_trans hb (Nat.mul_le_mul_left b h)

theorem densityAfterAreaBound (n b c active emptyFailures : Nat)
    (h : active ≤ c*n) (hb : emptyFailures ≤ b*active) :
    emptyFailures ≤ b*c*n := by
  calc
    emptyFailures ≤ b*active := hb
    _ ≤ b*(c*n) := Nat.mul_le_mul_left b h
    _ = b*c*n := by simp [Nat.mul_assoc]

/-- A squared positive late-time response cannot be sustained with O(n^-2)
occupied-cell density and o(n²) averaged squared local word norm.
The analytic statement uses Cauchy--Schwarz with these factors. -/
theorem responseBudget (occup area moment threshold n : Nat)
    (h : occup ≤ area*n) (g : moment ≤ threshold*n^2) :
    occup*moment ≤ area*threshold*n^3 := by
  calc
    occup*moment ≤ (area*n)*(threshold*n^2) := Nat.mul_le_mul h g
    _ = area*threshold*n^3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl

end LQG.Geometry.HLLActualEmptyStarRefinementObstruction
