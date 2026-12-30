import LQG.Geometry.ALMDustTetraEdgeRateTomography
/-! The covariance/rate calibration of actual spin-two dust-clock
through-vertex area velocities, and the explicit periodic Kuhn cell. -/
namespace LQG.Geometry.ALMDustAreaNoiseField
open LQG.Geometry.QSDMilneBulkHeatSpectrum
open LQG.Geometry.ALMDustTetraEdgeRateTomography
open Lean.Grind

private theorem squarePos (q : Rat) : 0 ≤ q^2 := by
  by_cases h : 0≤q
  · have h' := Rat.mul_nonneg h h
    grind
  · have hn : 0≤ -q := by grind
    have h' := Rat.mul_nonneg hn hn
    grind

def wedge (r c x y : Rat) : Rat :=
  r*((13/10)*(x^2+y^2)-(8/5)*c*x*y)

/-- Positive expresssion controls anisotropy even at large cosines:
the covariance of a given wedge is bounded below by r/2 times
the two squared arguments. -/
theorem wedgeLower (r c x y : Rat) (hr : 0≤r) (ha : -1≤c) (hb : c≤1) :
    (r/2)*(x^2+y^2) ≤ wedge r c x y := by
  have hc : 0 ≤ (1-c)*(1+c) := by
    apply Rat.mul_nonneg <;> grind
  have hs := squarePos (x-c*y)
  have hy := squarePos y
  have ht := Rat.mul_nonneg hc hy
  have temp : 0 ≤ x^2+y^2-2*c*x*y := by grind
  have hm := Rat.mul_nonneg hr temp
  unfold wedge; grind

/-- Polarized spin-two Haar traces relative to the unpolarized
opening-rate Haar norm. The link has outgoing/opposite endpoint signs. -/
theorem haarRatios (c : Rat) :
    (13/5:Rat)/2=13/10 ∧ (-8*c/5)/2= -4*c/5 := by
  constructor <;> grind

def a : Vec Int := ⟨1,0,0⟩
def b : Vec Int := ⟨1,1,0⟩
def c : Vec Int := ⟨1,1,1⟩

theorem kuhnAllNormalDots :
    let p := n₀ a b c; let q := n₁ a b c
    let r := n₂ a b c; let s := n₃ a b c
    [dot p p,dot q q,dot r r,dot s s]=[1,2,2,1] ∧
    [dot p q,dot p r,dot p s,dot q r,dot q s,dot r s]=[-1,0,0,-1,0,-1] := by
  decide +kernel

theorem kuhnIncidentRates (g : Rat) :
    (13/10)*(g+2*g+g)=(26/5)*g ∧
    (13/10)*(g+3*g+2*g)=(39/5)*g ∧
    (-4/5)*(-1/2)*(3*g)=(6/5)*g := by
  repeat' constructor <;> grind

/-- For six congruent tetrahedra per cube of volume h³, the
continuum noise covariance is Σ/6 with volume-weighted readouts. -/
theorem kuhVarianceScale (v : Rat) : 6*(v/6)^2=v^2/6 := by grind

end LQG.Geometry.ALMDustAreaNoiseField
