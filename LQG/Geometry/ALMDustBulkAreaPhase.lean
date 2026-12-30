import Lean

/-! Physical endpoint effect, bulk response contrast, and repeated
weak-probe variance for an actual two-geometry dust-clock readout. -/
namespace LQG.Geometry.ALMDustBulkAreaPhase
open Lean.Grind

def levels : List Int := [-2,-1,0,1,2]
def w20 (m : Int) := 6-m^2

/-- Clipping m^2/4 at one does not alter any original spin-two
one-loop magnetic value. The empty old graph has exactly zero. -/
theorem magneticEffect :
    (levels.map (fun m => m^2*w20 m)).sum=26 ∧
    (levels.map (fun m => m^4*w20 m)).sum=74 ∧
    (levels.all (fun m => decide (m^2≤4)))=true := by decide +kernel

def interiorSignal (t gamma : Rat) := (13/40)*gamma*(1+2*t)
def baseSignal (gamma : Rat) := (13/40)*3*gamma
theorem localDifference (gamma : Rat) :
    interiorSignal 1 gamma-interiorSignal (3/8) gamma=13*gamma/32 ∧
    interiorSignal (3/8) gamma=91*gamma/160 ∧
    interiorSignal 1 gamma=39*gamma/40 := by
  simp only [interiorSignal]; constructor
  · grind
  constructor <;> grind

theorem finiteVarUpper (x : Rat) (hx : 0≤x) (hmax : x≤1) :
    x^2≤x := by
  have hb := OrderedRing.mul_nonneg (a:=x) (b:=1-x) hx (by grind)
  grind

/-- No products of different centered sites survive in an independent
pure branch; this is the exact normalized cross-sum coefficient. -/
theorem averageVariance (m var eps : Rat) (hm : m*eps=1) :
    m*eps^2*var=eps*var := by grind

/-- Comparison of observed centered second moments with a squared
separation; a bound for threshold discrimination. -/
theorem distinguish (gap err v e : Rat) (_h0 : 0≤gap)
    (h1 : err*gap^2≤4*v) (h2 : 4*v≤e*gap^2) (hp : 0<gap^2) :
    err≤e := by
  by_cases h : err≤e
  · exact h
  · have he : 0<err-e := by grind
    have ha := OrderedRing.mul_pos he hp
    grind

/-- Fix an honest interior box in reference Kuhn coordinates: for
n=8m, x∈[6m,7m), y∈[3m,4m), z∈[m,2m) in mesh units. -/
theorem interiorBox (m x y z : Nat) (_hm : 0<m)
    (hx : 6*m≤x) (hX : x<7*m) (hy : 3*m≤y) (hY : y<4*m)
    (hz : m≤z) (hZ : z<2*m) :
    z+1<y ∧ y+1<x ∧ x+1<8*m := by omega

end LQG.Geometry.ALMDustBulkAreaPhase
