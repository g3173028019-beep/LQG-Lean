import Init.Grind

namespace LQG.Continuum.EPRLRiemannClock

abbrev ℚ := Rat

/-- The mixed curvature block has zero trace by the algebraic Bianchi
identity. Ric_0i records its antisymmetric part. -/
def mixedRicci (m23 m32 m31 m13 m12 m21 : ℚ) :
    ℚ × ℚ × ℚ := (m23-m32,m31-m13,m12-m21)

theorem mixedVacuum (m23 m32 m31 m13 m12 m21 : ℚ) :
    mixedRicci m23 m32 m31 m13 m12 m21 = (0,0,0) ↔
    m23=m32 ∧ m31=m13 ∧ m12=m21 := by
   simp only [mixedRicci, Prod.mk.injEq]; grind

/-- The −+++ sign makes the time trace enter with a minus sign. -/
def ricDiag (e k tK : ℚ) := -e + tK - k
def scalar (tE tK : ℚ) := -2*tE + 2*tK

theorem einsteinDiag (e k tE tK : ℚ) :
    ricDiag e k tK - scalar tE tK/2 = -e-k+tE := by
   unfold ricDiag scalar; grind

theorem einsteinEnergy (tE tK : ℚ) :
    tE + scalar tE tK/2 = tK := by unfold scalar; grind

theorem scalarByTrace (e1 e2 e3 k1 k2 k3 : ℚ) :
    -(e1+e2+e3) + ricDiag e1 k1 (k1+k2+k3)
    + ricDiag e2 k2 (k1+k2+k3) + ricDiag e3 k3 (k1+k2+k3)
    = scalar (e1+e2+e3) (k1+k2+k3) := by
  unfold ricDiag scalar; grind

theorem constantCurvature (c : ℚ) :
    ricDiag (-c) c (3*c)=3*c ∧ scalar (-3*c) (3*c)=12*c := by
  unfold ricDiag scalar;grind

def alpha₁ : ℚ := -171911423/245252063232
def beta₁ : ℚ := -273491336/5120973
def alpha₂ : ℚ := -84062795605/82494004690944
def beta₂ : ℚ := 8318064332/132500907

theorem scalarModesIndependent :
    alpha₁*beta₂-alpha₂*beta₁ = -28636404865607449/290943230498758656 ∧
    alpha₁*beta₂-alpha₂*beta₁ ≠ 0 := by decide +kernel

theorem scalarDecode (x y : ℚ) :
    beta₂*(alpha₁*x+beta₁*y) - beta₁*(alpha₂*x+beta₂*y) =
      (alpha₁*beta₂-alpha₂*beta₁)*x ∧
    alpha₁*(alpha₂*x+beta₂*y) - alpha₂*(alpha₁*x+beta₁*y) =
      (alpha₁*beta₂-alpha₂*beta₁)*y := by grind

theorem actualGainsAndGramBudget :
   (15040343/346112:ℚ)/(4*(1141/7904)^2)=5429563823/10415048 ∧
   (1/140000000:ℚ) <
    (1782/100000000)*(15040343/346112)*(61/50000000)/(16*(1/128)) := by
   decide +kernel

end LQG.Continuum.EPRLRiemannClock
