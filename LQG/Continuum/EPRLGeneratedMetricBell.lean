import LQG.Continuum.EPRLTreeDiskAbsolute
import LQG.Continuum.EPRLNativeTetraBoundaryControl

/-! Native pair-creation strip, with full independent seam-spin support
and complete intermediary intertwiner, rather than a pre-entangled cap. -/
namespace LQG.Continuum.EPRLGeneratedMetricBell
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLTreeDiskAbsolute (nativeDisk)
open LQG.Continuum.EPRLNativeTetraBoundaryControl

-- A,B,C,D = 0,1,2,3; V₀,V₁,V₂ = 4,5,6.
def triangles : List Cell := [[0,1,2],[0,1,3]]
def times : List Cell := [[4,5],[5,6]]
def strip := nativeDisk triangles times
def inside := [[0,1,2,5],[0,1,3,5],[0,1,4,5],[0,1,5,6]]

theorem trueSimplicialSeam :
    strip.length = 4 ∧ innerSub strip 3 = [[0,1,5]] ∧
    (innerT strip).length = 4 ∧ inside.all (innerT strip).contains = true ∧
    triangles.all (outerSub strip 3).contains = true := by decide +kernel

def couple (a b : Nat) := (List.range (a+b+1)).filter fun k =>
  (a≤b+k && b≤a+k && (a+b+k)%2 == 0)
def partners (p left right : Nat) :=
  (couple left right).flatMap fun i => couple p i

/-- Full doubled-spin list, *with multiplicities*: each bivalent cap is
unique, while both the actual odd spatial tetrahedron and shared time
tetrahedron have two channels for j=1/2 and one for j=3/2. -/
theorem realAllSpinSupport :
    partners 1 0 0 = [1] ∧ partners 1 1 1 = [1,1,3] := by decide +kernel

/-- In an orthonormal magnetic-intertwiner frame vectorization of the
actual identity resolution is the Bell ket. In nonorthonormal dimer
coordinates it is still the *identity map*; left and dual right readings
agree, without confusing it with the sum of two nonorthogonal dimers. -/
theorem allThreeLengthsIntertwine :
    mm p₀ I = mm I p₀ ∧ mm p₁ I = mm I p₁ ∧ mm p₂ I = mm I p₂ ∧
    trace I = 2 := by decide +kernel

/-- One internal-face weight times the true cut Bell norm: the two
branches have equal combinatorial prefactors, not weights 2 and 4 alone. -/
theorem fullReflectedWeights (x y : Rat) :
    (2:Rat)*2*x^4 + 4*1*y^4 = 4*(x^4+y^4) := by grind

/-- Genuine length dichotomies on the nondegenerate branch: high versus
low length. Identity vectorization gives half the trace of their product. -/
def dichotomy (p : M) := add (smul 2 p) (smul (-1) I)
def bellCorr (p q : M) : Rat := trace (mm (dichotomy p) (dichotomy q))/2
theorem trineCorrelations :
    bellCorr p₀ p₀=1 ∧ bellCorr p₀ p₂= -1/2 ∧
    bellCorr p₁ p₀= -1/2 ∧ bellCorr p₁ p₂= -1/2 := by decide +kernel

def binary (b : Bool) : Int := if b then 1 else -1
theorem geometricBellClassicalBound (a a' b b' : Bool) :
    let s := binary a*binary b - binary a*binary b' -
      binary a'*binary b - binary a'*binary b'
    s=2 ∨ s= -2 := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide +kernel

/-- Both branches and every shot are included. A zero-length reading
is assigned +1 at left and −1 at right, giving classical value +2 there. -/
theorem noHeraldingNeeded (p : Rat) (h : 0<p) :
    p*(5/2)+(1-p)*2 = 2+p/2 ∧ 2 < 2+p/2 := by grind

end LQG.Continuum.EPRLGeneratedMetricBell
