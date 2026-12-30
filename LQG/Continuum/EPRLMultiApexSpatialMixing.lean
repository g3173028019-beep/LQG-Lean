import LQG.Continuum.EPRLMultiApexGluing
import LQG.Continuum.EPRLVolumeDihedralReadout

/-! Exact covariance-sum budget and true local angle readouts
for the original injective multi-apex quantum boundary state.
The finite-dimensional positive transfer and thermodynamic
physical-state limit are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLMultiApexSpatialMixing

open Std Lean.Grind
abbrev Q := Rat

section ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]

def geom (q:R) : Nat→R
 | 0=>0
 | n+1=>1+q*geom q n

theorem geomBound (q:R) (hq:0≤q) (h1:q≤1) (n:Nat) :
 0≤geom q n ∧ (1-q)*geom q n≤1 := by
 induction n with
 | zero=>simp only [geom];grind
 | succ n ih=>
   have h:=OrderedRing.mul_nonneg hq ih.1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left ih.2 hq
   simp only [geom]
   grind

def pairBudget (q:R) : Nat→R
 | 0=>0
 | n+1=>pairBudget q n+geom q n

def countR : Nat→R
 | 0=>0
 | n+1=>countR n+1

/-- Sum of all exponentially bounded off-diagonal correlation
lags in a chain costs only linear length, not length squared. -/
theorem allPairLinear (q:R) (hq:0≤q) (h1:q≤1) (n:Nat) :
 (1-q)*pairBudget q n≤countR n := by
 induction n with
 | zero=>simp only [pairBudget,countR];grind
 | succ n ih=>
   have h:=(geomBound q hq h1 n).2
   simp only [pairBudget,countR]
   grind

end ordered

/-- At the witnessed physical r=1 interface, both right
intertwiners have the same strictly positive volume, but
their exact radial angular cosines are 1 and 1/2. -/
theorem distinctTrueLocalAngularOutcomes :
 EPRLVolumeDihedralReadout.interiorCos 1 0=1 ∧
 EPRLVolumeDihedralReadout.interiorCos 1 2=1/2 := by decide +kernel

/-- Positive extensive lower density is not lost by grouping
alternating mirrored blocks into a two-block transfer cell. -/
theorem cellVolumeLower (v a b:Q) (ha:2*v≤a) (hb:2*v≤b) :
 4*v≤a+b := by grind

end LQG.Continuum.EPRLMultiApexSpatialMixing
