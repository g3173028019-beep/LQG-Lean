import LQG.Canonical.CubicDustComplexAuditMatrix
import LQG.Canonical.CubicDustPositiveSchurSolver

/-! Complete finite rational-complex positive shifted solver via the
verified real block map, with uniqueness and true residual norm bound.
This is the actual inverse algebra used at a finite regular root's
positive resolvent quadrature node. -/
namespace LQG.Canonical.CubicDustComplexPositiveSolver
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustComplexAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate
open LQG.Canonical.CubicDustPositiveSchurSolver

abbrev CVec := Vec × Vec

def complexShiftReal (n : Nat) (R I : Mat) (s : Rat) (p : CVec) : Vec :=
  add (realAct n R I p.1 p.2) (smul s p.1)
def complexShiftImag (n : Nat) (R I : Mat) (s : Rat) (p : CVec) : Vec :=
  add (imagAct n R I p.1 p.2) (smul s p.2)

def combine (n : Nat) (p : CVec) : Vec := concat n p.1 p.2

def split (n : Nat) (z : Vec) : CVec := (fun i=>z i,fun i=>z (n+i))

theorem combineSplit (n : Nat) (z : Vec) (i : Nat) : combine n (split n z) i=z i := by
  unfold combine split concat
  by_cases h : i<n
  · simp [h]
  · simp [h]
    congr 1
    omega

theorem combineFirst (n : Nat) (p : CVec) (i : Nat) (hi : i<n) : combine n p i=p.1 i := by
  simp [combine,concat,hi]

theorem combineSecond (n : Nat) (p : CVec) (i : Nat) : combine n p (n+i)=p.2 i := by
  have h : ¬n+i<n := by omega
  have hn : n+i-n=i := by omega
  simp [combine,concat,h,hn]

/-- The actual positive shifted realification acts componentwise
as the true complex matrix plus a real scalar identity. -/
theorem shiftFirst (n : Nat) (R I : Mat) (s : Rat) (p : CVec) (i : Nat) (hi : i<n) :
    applyShift (n+n) (realify n R I) s (combine n p) i=complexShiftReal n R I s p i := by
  unfold applyShift complexShiftReal add smul combine
  rw [realifyFirst n R I p.1 p.2 i hi]
  simp [concat,hi]

theorem shiftSecond (n : Nat) (R I : Mat) (s : Rat) (p : CVec) (i : Nat) :
    applyShift (n+n) (realify n R I) s (combine n p) (n+i)=complexShiftImag n R I s p i := by
  unfold applyShift complexShiftImag add smul combine
  rw [realifySecond]
  have h : ¬n+i<n := by omega
  have hn : n+i-n=i := by omega
  simp [concat,h,hn]

/-- Constructive rational complex solve using the proven positive
real block solver, with no candidate success condition. -/
def solveComplexShift (n : Nat) (R I : Mat) (s : Rat) (f : CVec) : CVec :=
  split n (solve (n+n) (shiftMatrix (realify n R I) s) (combine n f))

theorem complexSolveSound (n : Nat) (R I : Mat) (s : Rat) (f : CVec)
    (hs : 0<s) (hh : Hermitian n R I) (hp : ComplexPSD n R I) :
    (∀ i<n,complexShiftReal n R I s (solveComplexShift n R I s f) i=f.1 i) ∧
    (∀ i<n,complexShiftImag n R I s (solveComplexShift n R I s f) i=f.2 i) := by
  let z:=solve (n+n) (shiftMatrix (realify n R I) s) (combine n f)
  let p:=split n z
  have hsol:=solvePositiveShift (n+n) (realify n R I) (combine n f) s hs
      (hermitianRealSym n R I hh) (complexPositiveRealBlock n R I hp)
  have he : combine n p=z := by
    funext i
    exact combineSplit n z i
  constructor
  · intro i hi
    change complexShiftReal n R I s p i=f.1 i
    rw [←shiftFirst n R I s p i hi,he]
    change applyShift (n+n) (realify n R I) s z i=f.1 i
    rw [hsol i (by omega),combineFirst n f i hi]
  · intro i hi
    change complexShiftImag n R I s p i=f.2 i
    rw [←shiftSecond n R I s p i,he]
    change applyShift (n+n) (realify n R I) s z (n+i)=f.2 i
    rw [hsol (n+i) (by omega),combineSecond n f i]

/-- Combine separate component equalities into the actual real
block source equation, with both halves explicitly accounted for. -/
theorem combineSolves (n : Nat) (R I : Mat) (s : Rat) (f p : CVec)
    (hr : ∀ i<n,complexShiftReal n R I s p i=f.1 i)
    (hi : ∀ i<n,complexShiftImag n R I s p i=f.2 i) :
    ∀ i<n+n,applyShift (n+n) (realify n R I) s (combine n p) i=combine n f i := by
  intro i hb
  by_cases h0 : i<n
  · rw [shiftFirst n R I s p i h0,hr i h0,combineFirst n f i h0]
  · let j:=i-n
    have hj : j<n := by unfold j; omega
    have he : i=n+j := by unfold j; omega
    rw [he,shiftSecond,hi j hj,combineSecond]

theorem complexSolveUnique (n : Nat) (R I : Mat) (s : Rat) (f p q : CVec)
    (hs : 0<s) (hp : ComplexPSD n R I)
    (hpR : ∀ i<n,complexShiftReal n R I s p i=f.1 i)
    (hpI : ∀ i<n,complexShiftImag n R I s p i=f.2 i)
    (hqR : ∀ i<n,complexShiftReal n R I s q i=f.1 i)
    (hqI : ∀ i<n,complexShiftImag n R I s q i=f.2 i) :
    (∀ i<n,p.1 i=q.1 i) ∧ (∀ i<n,p.2 i=q.2 i) := by
  have he:=shiftedUnique (n+n) (realify n R I) s (combine n f) (combine n p) (combine n q)
    hs (complexPositiveRealBlock n R I hp)
    (combineSolves n R I s f p hpR hpI) (combineSolves n R I s f q hqR hqI)
  constructor
  · intro i hi
    have h:=he i (by omega)
    rw [combineFirst n p i hi,combineFirst n q i hi] at h
    exact h
  · intro i hi
    have h:=he (n+i) (by omega)
    rw [combineSecond,combineSecond] at h
    exact h

/-- The residual certificate controls the actual combined complex
error norm, by the already proved exact realification norm equality. -/
def complexNormSq (n : Nat) (p : CVec) : Rat := dot n p.1 p.1+dot n p.2 p.2

def csub (p q : CVec) : CVec := (sub p.1 q.1,sub p.2 q.2)

def complexResidual (n : Nat) (R I : Mat) (s : Rat) (f p : CVec) : CVec :=
    csub f (complexShiftReal n R I s p,complexShiftImag n R I s p)

theorem combineSub (n : Nat) (p q : CVec) : combine n (csub p q)=sub (combine n p) (combine n q) := by
  funext i
  by_cases hi : i<n
  · simp [combine,csub,concat,hi,sub]
  · simp [combine,csub,concat,hi,sub]

theorem combineNorm (n : Nat) (p : CVec) :
    dot (n+n) (combine n p) (combine n p)=complexNormSq n p := by
  exact realBlockNorm n p.1 p.2

theorem combineResidual (n : Nat) (R I : Mat) (s : Rat) (f p : CVec) :
    combine n (complexResidual n R I s f p)= sub (combine n f) (applyShift (n+n) (realify n R I) s (combine n p)) := by
  funext i
  by_cases hi : i<n
  · unfold complexResidual
    rw [combineSub]
    unfold sub
    rw [combineFirst n (complexShiftReal n R I s p,complexShiftImag n R I s p) i hi,shiftFirst n R I s p i hi]
  · let j:=i-n
    have he : i=n+j := by unfold j; omega
    rw [he]
    unfold complexResidual
    rw [combineSub]
    unfold sub
    rw [combineSecond n (complexShiftReal n R I s p,complexShiftImag n R I s p) j,shiftSecond]

theorem complexResidualBound (n : Nat) (R I : Mat) (s : Rat) (f x y : CVec)
    (hs : 0<s) (hp : ComplexPSD n R I)
    (hR : ∀ i<n,complexShiftReal n R I s x i=f.1 i)
    (hI : ∀ i<n,complexShiftImag n R I s x i=f.2 i) :
    s^2*complexNormSq n (csub x y)≤complexNormSq n (complexResidual n R I s f y) := by
  have h:=inverseResidualNorm (n+n) (realify n R I) s (combine n f) (combine n x) (combine n y)
      hs (complexPositiveRealBlock n R I hp) (combineSolves n R I s f x hR hI)
  rw [←combineSub,←combineResidual,combineNorm,combineNorm] at h
  exact h

#print axioms complexSolveSound
#print axioms complexSolveUnique
#print axioms complexResidualBound
end LQG.Canonical.CubicDustComplexPositiveSolver
