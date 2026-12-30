import Lean
/-! CP14: physical failure of large-spin four-face closure in the common
ALM vacuum code, and the exact finite conditioned exterior AL readout.
All recurrences keep the finite-dimension factors, not Gaussian closure. -/
namespace LQG.Geometry.ALM2015ScreenedClosureReadout

/-- Twice the SU(2) multiplicity of total s on four old spins k,
d=2k+1, 0≤s≤d−1. The subtraction accounts for the omitted
pairs whose upper triangle inequality j+l≥s fails. -/
def twiceLow (d s : Int) := 2*d*(2*s+1)-3*s*(s+1)

def lowCDF12 (d m : Int) :=
  4*d*(m+1)*(2*m+1)*(2*m+3)-9*m*(m+1)^2*(m+2)

theorem lowMassCorrect (d s : Int) :
    lowCDF12 d s-lowCDF12 d (s-1)=6*(2*s+1)*twiceLow d s := by
  unfold lowCDF12 twiceLow
  grind

theorem singletWeight (d : Int) : lowCDF12 d 0=12*d := by
  unfold lowCDF12
  grind

/-- In the upper branch r=2N−m. This gives twelve times the number
of old magnetic states at J>m, N=2k. -/
def upperTail12 (N r : Int) :=
  r*(r+1)*(r+2)*(8*N+5-3*r)

theorem upperMassCorrect (N r : Int) :
    upperTail12 N (r+1)-upperTail12 N r =
      6*(2*(2*N-r)+1)*(r+1)*(r+2) := by
  unfold upperTail12
  grind

theorem joinAtTwoK (N : Int) :
    lowCDF12 (N+1) N+upperTail12 N N=12*(N+1)^4 := by
  unfold lowCDF12 upperTail12
  grind

/-- Actual off-diagonal Q=4q squared in the closed old intertwiner
in adjacent channels s−1 and s equals this numerator/(4s²−1). -/
def bondNum (d s : Int) := s^4*(d*d-s*s)^2

/-- 210*(2s+1) times the partial sum of squared Q bonds 1..s.
A polynomial discrete primitive avoids numerical/rounded spectra. -/
def prim (d s : Int) : Int :=
  let w := s*(s+1)
  w*(35*d^4*(w+1)-14*d^2*(3*w^2+w+1)+15*w^3-6*w^2+3*w+3)

theorem tracePrimitiveStep (d s : Int) :
    (2*s-1)*prim d s-(2*s+1)*prim d (s-1)=210*bondNum d s := by
  unfold prim bondNum
  grind

theorem tracePrimitiveStart (d : Int) : prim d 0=0 := by
  simp [prim]

theorem tracePrimitiveEnd (d : Int) :
    prim d (d-1)=(2*d-1)*d*(d^2-1)*(4*d^2-1)*(d^2+3) := by
  unfold prim
  grind

/-- Finite normalized trace of Q² on the ordinary singlets, times
105; the factor 2/d converting the sum of squared bonds into trace
is accounted for in the endpoint formula. -/
def traceQ2Times105 (d : Int) := (d^2-1)*(4*d^2-1)*(d^2+3)

theorem exactLowSpins :
    traceQ2Times105 2=105*3 ∧ traceQ2Times105 3=105*32 := by decide

theorem largeSpinCoefficient (k : Int) :
    traceQ2Times105 (2*k+1) =
      256*k^6 + 768*k^5 + 1072*k^4 + 864*k^3 + 352*k^2 + 48*k := by
  unfold traceQ2Times105
  grind

#print axioms lowMassCorrect
#print axioms upperMassCorrect
#print axioms joinAtTwoK
#print axioms tracePrimitiveStep
#print axioms tracePrimitiveEnd
#print axioms largeSpinCoefficient
end LQG.Geometry.ALM2015ScreenedClosureReadout
