import Init.Grind
namespace LQG.Continuum.EPRLNullOpticalReadout
abbrev Q := Rat

/-- Null direction k=e0+e3, screen e1,e2, bivector conventions
X=p0 qs-q0 ps, Y=ps × qs. These are the actual null tidal entries,
not the corresponding spacelike rotation curvatures. -/
def T11 (e11 k22 m12 : Q) := e11+k22+2*m12
def T22 (e22 k11 m21 : Q) := e22+k11-2*m21
def T12 (e12 k12 m11 m22 : Q) := e12-k12+m22-m11

theorem screenTrace (e11 e22 e33 k11 k22 m12 m21 : Q) :
    T11 e11 k22 m12+T22 e22 k11 m21 =
    (e11+e22+e33)+(-e33+k11+k22)+2*(m12-m21) := by
  unfold T11 T22;grind

theorem independentTraceShear (a b c : Q) :
    (a+b)/2+(a-b)/2=a ∧ (a+b)/2-(a-b)/2=b ∧
    (a+b)^2/2 + 2*((a-b)/2)^2+2*c*c = a*a+b*b+2*c*c :=
  by grind

theorem pureConstantCurvature (κ : Q) :
    T11 (-κ) κ 0=0 ∧ T22 (-κ) κ 0=0 ∧ T12 0 0 0 0=0 :=
  by unfold T11 T22 T12; grind

theorem oppositeNullWeyl (e11 e22 e12 m12 m11 m22 : Q) :
    T11 e11 (-e22) m12+T22 e22 (-e11) m12=0 ∧
    (T11 e11 (-e22) m12-T22 e22 (-e11) m12)/2 = e11-e22+2*m12 ∧
    T12 e12 (-e12) m11 m22=2*e12+m22-m11 := by
  unfold T11 T22 T12; grind

/-- Euclidean norm of the dual null Ricci contraction in the
independent-component Ricci chart. Its time-space coordinates (2x,2y,2z)
and spatial off-diagonals have factor two. -/
theorem nullContractionNorm (x y z : Q) (unit : x*x+y*y+z*z=1) :
    1+x^4+y^4+z^4+4*(x*x+y*y+z*z)+
      4*(x*x*y*y+x*x*z*z+y*y*z*z)=7-x^4-y^4-z^4 := by
  have hh : (x*x+y*y+z*z)^2=(1:Q) := by rw [unit]; decide +kernel
  grind

theorem nullContractionTraceAxis (x y z : Q) (unit : x*x+y*y+z*z=1) :
    -1+x*x+y*y+z*z=0 := by grind

theorem actualNullGainBudget :
    (4*140000000:Q)^2 > (140000000:Q)^2 * (40/3) := by decide +kernel

end LQG.Continuum.EPRLNullOpticalReadout
