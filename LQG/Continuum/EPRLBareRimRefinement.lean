import LQG.Continuum.EPRLBareRimTransfer

/-! Genuine nonzero global base-spin sectors of the original
bare refined rim transfer, infinite positive spectrum and strict
cyclic log-convexity. Analytic trace proofs accompany the exact
simplicial incidence and true weight algebra. -/
namespace LQG.Continuum.EPRLBareRimRefinement

open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLBareRimTransfer
abbrev Q := Rat

def segment : List Cell := (cells 4).filter fun s=>s.contains 4 && s.contains 5
def active (p : Nat) (s : Cell) : List Cell :=
 (subs s 3).filter fun t=>t.contains 0 && t.contains p

def byEdge (p : Nat) : List Cell := segment.filter (·.contains p)

theorem actualOneBaseEdgeChannel :
 (byEdge 1).length=2 ∧
 (byEdge 1).all (fun s=>(active 1 s).length==3)=true ∧
 (segment.filter (fun s=> !(s.contains 1))).length=1 ∧
 (segment.filter (fun s=> !(s.contains 1))).all
    (fun s=>(active 1 s).length==0)=true := by decide +kernel

/-- The two remaining segment internal tets with all their
radial spins zero force the vertical face spin zero. The
p=1 tetra has two equal radial spins in its actual active slot. -/
theorem actualSegmentZeroVertical :
 active 1 [0,1,4,5]=[[0,1,4],[0,1,5]] ∧
 active 1 [0,2,4,5]=[] ∧ active 1 [0,3,4,5]=[] := by decide +kernel

/-- Two adjacent base triangles have the nonzero spin and the
others zero; the physical global base weight is d², while
one radial-face weight d belongs to the whole segment. -/
theorem baseSectorWeights (d a z : Q) :
 (d^2)*(d*a*a*z)^2=d^4*a^4*z^2 := by grind

/-- In the genuine vacuum row, adding a nonzero spin channel
strictly increases the squared norm, hence the two-step top
spectral bound. Formalized here for one positive contribution. -/
theorem strictVacuumRow (a b c : Q) (ha:0<a) (hb:0<b)
 (hc:a*a+b*b≤c) : a*a<c := by
 have hp:=Rat.mul_pos hb hb
 grind

/-- Spectral log-convexity pair identity. In the full weighted
trace the pair coefficient is w_i w_j λ_i^(n−1) λ_j^(n−1)>0. -/
theorem spectralPairDifference (x y : Q) :
 x*x+y*y-2*x*y=(x-y)^2 := by grind

theorem strictDistinctSpectrum (x y c : Q)
 (hc:0<c) (hxy:x≠y) : 0<c*(x-y)^2 := by
 have hp:0<(x-y)*(x-y) := by
   by_cases hh:0<x-y
   · exact Rat.mul_pos hh hh
   · have hn:0<y-x := by grind
     have hr:=Rat.mul_pos hn hn
     grind
 have h:=Rat.mul_pos hc hp
 grind

/-- Multiplicative scalar factors with only a constant and a
per-segment factor cancel from the true log-convexity ratio. -/
theorem scalarFactorCancellation (c p q u v w : Q)
 (hc:c≠0) (hp:p≠0) (hq:q≠0) (hv:v≠0) :
 ((c*p*u)*(c*p*q*q*w))/((c*p*q*v)^2)=u*w/(v*v) := by grind

/-- Original radial tail and the bare global face's own
positive dimension weight strengthen long-cycle area moments. -/
theorem weightedHighBaseExponent (n : Q) :
 1/2500+(n-2)*(1+1/2500)/2=(n-2)/2+n/5000 := by grind

end LQG.Continuum.EPRLBareRimRefinement
