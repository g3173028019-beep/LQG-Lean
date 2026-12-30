import Std

/-! The actual 4--2 exterior phase anchor: alternate geometric squared
lengths and possible compact-vector shared-edge alternatives differ.
Rational stock checks, not stationarity guessed from numerical roots. -/
namespace LQG.Continuum.EPRLFreeLengthExteriorAnchors

def geom (d : Rat) := 40/9-4*d^2/63
def vecAlt (d : Rat) := 4/3+d^2/42

def geoCandidates : List Rat :=
  [4, geom 7,geom (-5),geom (-3),geom 1]
def vectorCandidates : List Rat :=
  [vecAlt 12,vecAlt 10,vecAlt 6,vecAlt (-2),vecAlt (-6),vecAlt (-4)]

theorem stockGeometry :
    geoCandidates=[4,4/3,20/7,244/63,92/21] ∧ geoCandidates.eraseDups.length=5 :=
  by decide +kernel

-- For eta_i-eta_j in the actual regular base, n dot the difference
-- is 12,10,6, -2,-6,-4 and its squared norm is eight.
theorem vectorAlternatives :
    vectorCandidates=[100/21,26/7,46/21,10/7,46/21,12/7] ∧
    vectorCandidates.all (fun x => !geoCandidates.contains x)=true :=
  by decide +kernel

theorem unequalAreaDirections :
    ([(1:Rat),2,4].all fun x => decide (0<x^2))=true := by decide +kernel

theorem alternatePair (common dot x : Rat)
    (h : x=common-2*dot ∨ x=common+2*dot)
    (href : common-2*dot=4) :
    x=4 ∨ x=4+4*dot := by rcases h with k|k <;> grind

end LQG.Continuum.EPRLFreeLengthExteriorAnchors
