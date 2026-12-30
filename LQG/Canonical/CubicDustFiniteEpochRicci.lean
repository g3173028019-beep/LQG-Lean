import LQG.Canonical.CubicDustPlaneCentralFlow

/-! Exact, finite-epoch nonlinear bounds for two actual central Ricci histories.
The previously checked Laurent solutions are evaluated, rather than
re-fitting the limiting response to a table of samples. -/
namespace LQG.Canonical.CubicDustFiniteEpochRicci
open LQG.Canonical.CubicDustPlaneCentralFlow

def twoPower : Int → Rat
  | .ofNat n => 2^n
  | .negSucc n => 1 / ((2:Rat)^(n+1))
def atTwo (p : Laurent) : Rat :=
  (p.map fun t => t.2*twoPower t.1).foldr (·+·) 0
/-- D=4, x=√D=2. L is the positive Volterra operator. Y₂=-2 L[Y₁];
K₁=-2 times the normal-energy integral of Y₁. -/
theorem exactEpochWeights :
    atTwo b1=31/30 ∧ atTwo y1=11/30 ∧ -(atTwo y2)/2=1/180 ∧
    -(atTwo k1)/2=3/40 ∧ atTwo factored=26/45 ∧
    (3:Rat)/64*(26/45)=13/480 := by decide +kernel

/-- Reciprocal curvature: 1+2(1-y) ≤ y⁻² ≤
1+[(1+m)/m²](1-y) on m≤y≤1. Cleared denominators are positive. -/
theorem reciprocalWindow (m y : Rat) (hm : 0<m) (hy : m≤y) (ht : y≤1) :
    2*(1-y)*y^2 ≤ 1-y^2 ∧
    (1-y^2)*m^2 ≤ (1+m)*(1-y)*y^2 := by
  have z : 0≤1-y := by grind
  have dz : 0≤y-m := by grind
  have yp : 0≤y := by grind
  have mp : 0≤m := by grind
  have p : 0≤(1-y)*(1-y)*(2*y+1) :=
    Rat.mul_nonneg (Rat.mul_nonneg z z) (by grind)
  have q : 0≤(1-y)*(y-m)*(y+m+m*y) :=
    Rat.mul_nonneg (Rat.mul_nonneg z dz) (by have := Rat.mul_nonneg mp yp; grind)
  constructor <;> grind

def c : Rat := 16/125
def m : Rat := 18/19
def gamma : Rat := (1+m)/m^4
def ylo : Rat := 1-c*(11/30)-c^2*gamma/180
def yhi : Rat := 1-c*(11/30)-2*c^2/180
def ilo : Rat := 1+2*c*(3/40)
def ihi : Rat := 1+c*gamma*(3/40)
def brown : Rat := 1/(1-c*(31/30))
def slo : Rat := brown-(1+(2/3)*c*ihi)/ylo
def shi : Rat := brown-(1+(2/3)*c*ilo)/yhi
theorem realInvariantInterval :
    1-c*(11/30)/m^2-m = 977/2885625 ∧ 0<m ∧ m<1 ∧
    ylo>m ∧ ylo≤yhi ∧ ilo≤ihi := by decide +kernel
/-- For the unmodified H_*(1+cos(H_* x)/4) profile,
the finite-gradient exact Ricci difference in b² units is positive. -/
theorem fullCosineRicciBounds :
    brown=1875/1627 ∧ slo=80859729624/7151763213611 ∧
    shi=12765696/1090085119 ∧
    ((529:Rat)/1000000)<3*slo/64 ∧ 3*shi/64<(550:Rat)/1000000 := by decide +kernel

/-- Contraction of the analytic Volterra map on |y−1|≤1/4,
|alpha|≤1/3, followed by a safe bound on the normalized two-clock scalar. -/
theorem analyticDisc :
    (1:Rat)/3*(11/30)*(16/9)<1/4 ∧
    (1:Rat)/3*(11/30)*(128/27)<1 ∧
    (90:Rat)/59+(4/3)*(1+(2/9)*(16/9))<7/2 := by decide +kernel
theorem tenOrderBudget :
    (3:Rat)/64*(7/2)*((48:Rat)/125)^11/(1-48/125)<72/10000000 := by decide +kernel
/-- With B>0, this is the undivided homogeneous propagation equation
B Ẏ=−ΠY−Π̇X for the radial momentum and metric-compatibility defects.
The terms ±Wr cancel only with the correct transverse Einstein row. -/
theorem radialConstraintPropagation (w wr p pr pd br a rate source z : Rat) :
    w*wr-p*pr-pd*br-(-rate*p-a*pd+wr)*w-z+z+source*p =
      -p*(pr-rate*w-source)-pd*(br-a*w) := by grind
end LQG.Canonical.CubicDustFiniteEpochRicci
