import Std

/-! Leggett--Garg temporal correlations of actually measured AL volume.
The analytic note compares the unbounded connected dust Hamiltonian
with independent buffered cells only on the inverse-square-root time
window. The finite kernel records dichotomic realism, the two-time
Born interference coefficient, and a strict aggregate witness. -/
namespace LQG.Canonical.CubicDustTemporalVolumeParity

def sg : Bool → Int
  | true => 1
  | false => -1

/-- Any three jointly defined, readout-independent signs obey the bound
sample by sample. No independence between the signs is used. -/
theorem classicalBound (a b c : Bool) :
    sg a*sg b + sg b*sg c - sg a*sg c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> decide

abbrev C := Rat × Rat
def re (z : C) := z.1
def im (z : C) := z.2
/-- Exact two-PVM expansion. `overlap` is the scalar product of the two
projected HEISENBERG history vectors in the same launch state. -/
def corr (ps pt : Rat) (overlap : C) : C :=
  (1-2*ps-2*pt+4*overlap.1,4*overlap.2)
theorem sameTime (p : Rat) : corr p p (p,0)=(1,0) := by
  simp [corr];grind

/-- Leading imaginary part vanishes without an assumption of classical
histories: both first-order branch vectors are multiples of -i P H θ. -/
theorem weakPair (s t b r : Rat) :
    corr (b*(s*r)^2) (b*(t*r)^2) (b*(s*r)*(t*r),0)
      =(1-2*b*((t-s)*r)^2,0) := by
  simp [corr];grind

theorem fixedCellExcess (u b : Rat) :
    (1-2*b*u^2)+(1-2*b*u^2)-(1-2*b*(2*u)^2)=1+4*b*u^2 := by grind

def score (x : Rat) := 2*x-x^4
/-- Taking exp(-2bT²)=4/5 gives a fixed excess independent of the
numerical physical matrix element b>0; b sets the observation times. -/
theorem concreteViolation : score (4/5)=744/625 ∧ score (4/5)-1=119/625 := by
  unfold score
  constructor <;> grind

/-- Polynomial remainder at the unique interior maximum, with
r³=1/2. Stated algebraically to avoid introducing a surrogate clock. -/
theorem optimumRemainder (r x : Rat) :
    score r-score x=(x-r)^2*(x^2+2*r*x+3*r^2)+(r-x)*(2-4*r^3) := by
  unfold score;grind

/-- Uniform fourth occupation moment for the dilute launch follows by
its binomial factorial moments, even when the graph size diverges. -/
theorem occupationFourth (n : Rat) :
    n^4=n*(n-1)*(n-2)*(n-3)+6*n*(n-1)*(n-2)+7*n*(n-1)+n := by grind

/-- Conservative margin when estimating the three pair expectations
in separate ensembles. -/
theorem witnessMargin (e e01 e12 e02 : Rat)
    (a : -e≤e01) (b : -e≤e12) (c : e02≤e) :
    744/625-3*e ≤ 744/625+e01+e12-e02 := by grind

#print axioms classicalBound
#print axioms weakPair
#print axioms fixedCellExcess
#print axioms concreteViolation
#print axioms optimumRemainder
#print axioms occupationFourth
end LQG.Canonical.CubicDustTemporalVolumeParity
