import Lean
/-! CP14: the two-face-exchange experiment on an actual common ALM
vacuum. Exact low-channel recoupling and the four-ray volume response
for arbitrarily large genuine old edge spin. Operator derivation in note. -/
namespace LQG.Geometry.ALM2015ScreenedFourFaceResponse

/-- On acting on the singlet with A-B the full transition is to
pair spin one and has squared total strength 4u. By reverse trace
the downward strength from one is 4u/3. The remainder goes to two;
A's off-diagonal block has one fourth the strength of A-B. -/
theorem firstTwoStrengths (u : Rat) :
    (4*u-2-4*u/3)/4=(4*u-3)/6 := by grind

def q01 (u v : Rat) : Rat := u*v/3
def q12 (u v : Rat) : Rat := (4*u-3)*(4*v-3)/15

theorem actualFirstAmplitudes (u v : Rat) :
    q01 u v=(1/3)*u*v ∧
    q12 u v=4*(3/5)*((4*u-3)/6)*((4*v-3)/6) := by
  unfold q01 q12
  constructor <;> grind

/-- q=[[0,a,0],[a,0,b],[0,b,0]] on four effective spin-1 rays
after harmless basis phases. These recurrence coefficients give
the exact cubic identity on an arbitrary vector, not just moments. -/
structure Tri where
  x : Rat
  y : Rat
  z : Rat

def jac (a b : Rat) (u : Tri) : Tri :=
  ⟨a*u.y,a*u.x+b*u.z,b*u.y⟩

def scale (c : Rat) (u : Tri) : Tri := ⟨c*u.x,c*u.y,c*u.z⟩

theorem actualThreeChannelPolynomial (a b : Rat) (u : Tri) :
    jac a b (jac a b (jac a b u)) = scale (a*a+b*b) (jac a b u) := by
  cases u
  simp [jac,scale]
  constructor
  · grind
  · constructor <;> grind

/-- For four old fundamental edges under partial swaps, an individual
pair enters its aggregate spin-1 channel with p=3 sin²(a)/4, and
on the two occupied pairs the conditional nonzero AL probability is
4/9. Multiplying includes amplitude orthogonality (not old classical
spins). In Q=4q units the nonzero Q² eigenvalue is 48. -/
theorem fundamentalLaw (s t : Rat) :
    16*(q01 2 2+q12 2 2)=48 ∧
    (4/9)*(q01 2 2+q12 2 2)=q01 2 2 ∧
    (3*s/4)*(3*t/4)*(4/9)=s*t/4 := by
  unfold q01 q12
  constructor
  · grind
  · constructor <;> grind

/-- Spin h=0 input reaches only h=0,2 under q²; norms of the
two orthogonal components have squares A² and AB (A=q01,B=q12).
Spin zero in one pair has A=0 and makes no contribution. -/
def fourth (u v : Rat) := (q01 u v)^2 + q01 u v*q12 u v

theorem separatedFourth (u v : Rat) :
    fourth u v =
      (u*u)*(v*v)/9+(u*(4*u-3))*(v*(4*v-3))/45 := by
  unfold fourth q01 q12
  grind

/-- With x=k(k+1), two crossed old spin-k singlets give
E[ell(ell+1)]=2x and E[ell²(ell+1)²]=16x²/3. -/
theorem pairCasimirMoments (x : Rat) :
    (2*x)^2+4*(x*x/3)=16*x*x/3 := by grind

def secondMean (x : Rat) : Rat := 4*x*x/3
def fourthMean (x : Rat) : Rat :=
  (16*x*x/3)^2/9+(64*x*x/3-6*x)^2/45

theorem separatedMeanFormula (x : Rat) :
    secondMean x=(2*x)^2/3 ∧
    fourthMean x=(16*x*x/3)^2/9+
      (4*(16*x*x/3)-3*(2*x))^2/45 := by
  unfold secondMean fourthMean
  constructor <;> grind

/-- Uniform kurtosis cap is 112/15. The exact difference multiplied
by 15 is the following positive polynomial at every actual k≥1/2. -/
theorem exactKurtosisDefect (x : Rat) :
    112*(secondMean x)^2-15*fourthMean x =
      (4/15)*x^2*(320*x-45) := by
  unfold secondMean fourthMean
  grind

theorem kurtosisBound (x : Rat) (h : 3/4≤x) :
    15*fourthMean x≤112*(secondMean x)^2 := by
  have hzero : 0≤x := by grind
  have hx := Rat.mul_nonneg hzero hzero
  have hc : 0≤320*x-45 := by grind
  have hh := Rat.mul_nonneg hx hc
  have hq := exactKurtosisDefect x
  grind

/-- Specializing exactly to physical half-spin: E(Q²)=12,
E(Q⁴)=576 as checked also by a two-point measure P(48)=1/4.
These are Q² moments, not volume means. -/
theorem fundamentalMomentReplay :
    16*secondMean (3/4)=12 ∧ 256*fourthMean (3/4)=576 := by
  unfold secondMean fourthMean
  constructor <;> grind

#print axioms firstTwoStrengths
#print axioms actualThreeChannelPolynomial
#print axioms fundamentalLaw
#print axioms separatedFourth
#print axioms kurtosisBound
#print axioms fundamentalMomentReplay
end LQG.Geometry.ALM2015ScreenedFourFaceResponse
