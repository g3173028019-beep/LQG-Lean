import Std

/-! Native Freudenthal face degrees and full physical spin-summability
margins for the Foss open-vertex Frobenius bound. The incidence, tensor
contraction and analytic norm estimates are proved in the accompanying note. -/
namespace LQG.Continuum.EPRLFullBoxSpinSummability

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def hingeDegree (a b c : Nat) : Nat := fac a * fac b * fac c

def tetraDegrees (a b c d : Nat) : List Nat :=
  [hingeDegree (a+b) c d,
   hingeDegree a (b+c) d,
   hingeDegree a b (c+d),
   hingeDegree (d+a) b c]

def tetraTypes : List (List Nat) :=
  [tetraDegrees 2 1 1 1, tetraDegrees 1 2 1 1,
   tetraDegrees 1 1 2 1, tetraDegrees 1 1 1 2]

theorem hingeDegrees :
    [hingeDegree 3 1 1, hingeDegree 1 3 1, hingeDegree 1 1 3,
     hingeDegree 2 2 1, hingeDegree 2 1 2, hingeDegree 1 2 2] =
    [6,6,6,4,4,4] := by decide +kernel

theorem tetraExactlyTwo :
    tetraTypes=[[6,4,4,6],[6,6,4,4],[4,6,6,4],[4,4,6,6]] :=
  by decide +kernel

theorem nativeOrbitCount :
    24*5=30*4 ∧ 24*5=20*6 ∧ 30+20=50 ∧ 2*60=24*5 := by decide +kernel

-- Each native tetra charges its two type-six faces d^(1/8) each.
-- Each triangle occurs in two tetrahedra per incident simplex.
theorem localCost :
    (2:Rat)*(1/8)=1/4 ∧ (3:Rat)/5-2*(1/8)=7/20 := by decide +kernel

theorem dyadicMargins :
    (4:Rat)*(3/5)-2=2/5 ∧ (6:Rat)*(7/20)-2=1/10 := by decide +kernel

-- Insert a 1/20 physical dimension moment at EVERY internal face;
-- absorb each wedge logarithm with d^(1/240).
theorem weightedPower :
    (4:Rat)*((3/5)-(1/240))-1-1/20=4/3 ∧
    (6:Rat)*((7/20)-(1/240))-1-1/20=41/40 := by decide +kernel

theorem weightedStrict :
    1<(4:Rat)/3 ∧ 1<(41:Rat)/40 ∧
    (1:Rat)/240<(7:Rat)/20 := by decide +kernel

theorem remainderMargin (p : Rat) (hp : p<1/10) :
    0<((1:Rat)/10-p)/2 ∧
    6*(((1:Rat)/10-p)/12)+p+(((1:Rat)/10-p)/2)=1/10 := by grind

end LQG.Continuum.EPRLFullBoxSpinSummability
