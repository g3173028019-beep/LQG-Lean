import Std

/-! Exact native cube geometry and the matched-area discrepancy used
in the actual four-box layer pressure bound. The order-ideal gluing,
true norm bounds and curved geodesic calculations are in the note. -/
namespace LQG.Continuum.EPRLNativeCubeMetricLayer

def E1 : Rat := 16/9
def E2 : Rat := 161/90
def E3 : Rat := 163/90
def N : Rat := 1/2
def A2 : Rat := 9*E1^2+25*E2^2+49*E3^2-N^2

def D01 : Rat := E1^2*(A2-9*E1^2)
def D02 : Rat := E2^2*(A2-25*E2^2)
def D03 : Rat := E3^2*(A2-49*E3^2)
def D12 : Rat := E1^2*E2^2
def D13 : Rat := E1^2*E3^2
def D23 : Rat := E2^2*E3^2

theorem sixDifferentAreas :
    0<D12 ∧ D12<D13 ∧ D13<D23 ∧ D23<D03 ∧ D03<D02 ∧ D02<D01 :=
  by decide +kernel

theorem transverseMargins :
    0<N ∧ 0<N+3*E1 ∧
    A2-5*E2^2=170723/675 ∧ 0<A2-5*E2^2 ∧
    (2:Rat)*(9/16)^2<1 ∧ (2:Rat)^2/N^2>1 :=
  by decide +kernel

theorem actualCubeCounts :
    2^4-2=14 ∧ 6*2+4*6=36 ∧ 4*3*2=24 ∧ 24+36+36+14=110 :=
  by decide +kernel

def heron (a b c : Rat) : Rat :=
  (2*(a*b+a*c+b*c)-a^2-b^2-c^2)/16

theorem heronDifference (a b0 b1 c : Rat) :
    heron a b1 c-heron a b0 c =
      (b1-b0)*(2*(a+c)-b1-b0)/16 := by dsimp [heron]; grind

theorem chordLimit (a b ab : Rat) :
    2*(a+(a+b+2*ab))-2*b=4*(a+ab) := by grind

theorem dominantDifference (h1 h2 b m1 m2 M : Rat)
    (x : h1-b≤2*m1) (y : b-h2≤2*m2)
    (z : m1≤M) (w : m2≤M) : h1-h2≤4*M := by grind

-- One explicit admissible double-scale schedule, J=h^(-4):
-- area mismatch Jh, width sqrt(J), quantum area h²/J.
theorem oneJointScale :
    4-1=3 ∧ 2<3 ∧ 2+4=6 ∧ 3*4=12 := by decide +kernel

end LQG.Continuum.EPRLNativeCubeMetricLayer
