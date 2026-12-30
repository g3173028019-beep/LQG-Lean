import LQG.Canonical.CubicDustComplexAuditMatrix
import LQG.Canonical.CubicDustFourthRootCertificate

/-! Executable exact-rational finite audit predicates with kernel-checked
soundness. These verify finite data for the genuine original input/output
spectral comparison; they do not identify a finite matrix with the
unrestricted physical Hamiltonian. -/
namespace LQG.Canonical.CubicDustExecutableAudit
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustComplexAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate

theorem andSound (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1,p => allLt n p && p n

theorem allLtTrue (n : Nat) (p : Nat→Bool) (h : allLt n p=true) :
    ∀ i<n,p i=true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    change allLt n p && p n = true at h
    have h1:=andSound _ _ h
    by_cases he : i=n
    · subst i; exact h1.2
    · exact ih h1.1 i (by omega)

theorem allLtOfTrue (n : Nat) (p : Nat→Bool) (h : ∀ i<n,p i=true) :
    allLt n p=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change allLt n p && p n = true
    rw [ih (fun i hi=>h i (by omega)),h n (by omega)]
    rfl

def cells (m n : Nat) (p : Nat→Nat→Bool) : Bool := allLt m (fun i=>allLt n (p i))

theorem cellsTrue (m n : Nat) (p : Nat→Nat→Bool) (h : cells m n p=true) :
    ∀ i<m,∀ j<n,p i j=true := by
  intro i hi j hj
  exact allLtTrue n (p i) (allLtTrue m (fun k=>allLt n (p k)) h i hi) j hj

/-- Safe concrete list inputs: any genuine certificate reader checks
shape first rather than allowing ragged missing entries to masquerade
as prescribed zeros in the underlying function representation. -/
def listMat (xs : List (List Rat)) : Mat := fun i j=>(xs[i]?.getD [])[j]?.getD 0
def listVec (xs : List Rat) : Vec := fun i=>xs[i]?.getD 0

def checkShape (m n : Nat) (xs : List (List Rat)) : Bool :=
    decide (xs.length=m) && allLt m (fun i=>decide ((xs[i]?.getD []).length=n))

theorem checkShapeSound (m n : Nat) (xs : List (List Rat)) (h : checkShape m n xs=true) :
    xs.length=m ∧ ∀ i<m,(xs[i]?.getD []).length=n := by
  unfold checkShape at h
  have h1:=andSound _ _ h
  constructor
  · exact of_decide_eq_true h1.1
  · intro i hi
    exact of_decide_eq_true (allLtTrue _ _ h1.2 i hi)

def checkFactor (m n : Nat) (M F : Mat) (d : Vec) : Bool :=
  allLt m (fun i=>decide (0≤d i)) &&
    cells n n (fun i j=>decide (M i j=weightedGram m F d i j))

theorem checkFactorSound (m n : Nat) (M F : Mat) (d : Vec)
    (h : checkFactor m n M F d=true) : PSD n M := by
  unfold checkFactor at h
  have h1 := andSound _ _ h
  apply verifiedFactorPSD m n M F d
  · intro i hi
    exact of_decide_eq_true (allLtTrue _ _ h1.1 i hi)
  · intro i hi j hj
    exact of_decide_eq_true (cellsTrue _ _ _ h1.2 i hi j hj)

/-- Differenced matrices are checked in finite Loewner order through
an exact positive factor, not eigenvalues. -/
def checkLoewner (m n : Nat) (A B F : Mat) (d : Vec) : Bool :=
  checkFactor m n (matSub B A) F d

theorem checkLoewnerSound (m n : Nat) (A B F : Mat) (d : Vec)
    (h : checkLoewner m n A B F d=true) :
    ∀ x : Vec, quad n A x≤quad n B x := by
  have p:=checkFactorSound m n (matSub B A) F d h
  intro x
  have h0:=p x
  rw [quadSubMat] at h0
  grind

def checkSym (n : Nat) (M : Mat) : Bool :=
  cells n n (fun i j=>decide (M i j=M j i))

theorem checkSymSound (n : Nat) (M : Mat) (h : checkSym n M=true) : Sym n M := by
  intro i hi j hj
  exact of_decide_eq_true (cellsTrue n n _ h i hi j hj)

def checkEnvelope (n : Nat) (E rad : Mat) : Bool :=
  cells n n (fun i j=>decide (0≤rad i j ∧ -rad i j≤E i j ∧ E i j≤rad i j))

theorem checkEnvelopeSound (n : Nat) (E rad : Mat) (h : checkEnvelope n E rad=true) :
    Envelope n E rad := by
  intro i hi j hj
  exact of_decide_eq_true (cellsTrue n n _ h i hi j hj)

def checkRadiusFactor (m n : Nat) (midpoint rad F : Mat) (d : Vec) : Bool :=
  checkSym n rad && checkFactor m n (matSub midpoint (diag (rowRadius n rad))) F d

theorem checkRadiusSound (m n : Nat) (midpoint rad F : Mat) (d : Vec)
    (h : checkRadiusFactor m n midpoint rad F d=true) :
    ∀ A : Mat, Envelope n (matSub A midpoint) rad → PSD n A := by
  unfold checkRadiusFactor at h
  have h0:=andSound _ _ h
  intro A he
  exact intervalPSD n A midpoint rad (checkSymSound n rad h0.1) he
    (checkFactorSound m n (matSub midpoint (diag (rowRadius n rad))) F d h0.2)

def checkActualInterval (m n : Nat) (A midpoint rad F : Mat) (d : Vec) : Bool :=
  checkEnvelope n (matSub A midpoint) rad && checkRadiusFactor m n midpoint rad F d

theorem checkActualIntervalSound (m n : Nat) (A midpoint rad F : Mat) (d : Vec)
    (h : checkActualInterval m n A midpoint rad F d=true) : PSD n A := by
  unfold checkActualInterval at h
  have h0:=andSound _ _ h
  exact checkRadiusSound m n midpoint rad F d h0.2 A
    (checkEnvelopeSound n (matSub A midpoint) rad h0.1)

/-- Complex data check uses exact rational Hermitian realification,
so genuine imaginary spin/holonomy entries cannot be discarded. -/
def checkComplexFactor (m n : Nat) (R I F : Mat) (d : Vec) : Bool :=
  checkFactor m (n+n) (realify n R I) F d

theorem checkComplexFactorSound (m n : Nat) (R I F : Mat) (d : Vec)
    (h : checkComplexFactor m n R I F d=true) : ComplexPSD n R I :=
  positiveRealification n R I (checkFactorSound m (n+n) (realify n R I) F d h)

def checkShiftInverse (n : Nat) (M Y : Mat) (s : Rat) : Bool :=
  cells n n (fun i j=>decide (mm n (shiftMatrix M s) Y i j=eye i j))

theorem checkShiftInverseSound (n : Nat) (M Y : Mat) (s : Rat)
    (h : checkShiftInverse n M Y s=true) :
    ∀ f : Vec,∀ i<n,applyShift n M s (mv n Y f) i=f i := by
  intro f
  apply verifiedInverse n M Y s
  intro i hi j hj
  exact of_decide_eq_true (cellsTrue n n _ h i hi j hj)

/-- Actual shifted trial residual certificate: no assumption that the
trial was the exact inverse, and the normalized true inverse error is
paid by the certified full finite residual norm. -/
def checkTrialResidual (n : Nat) (M : Mat) (s : Rat) (f y : Vec) (radius : Rat) : Bool :=
  let r:=sub f (applyShift n M s y)
  decide (0≤radius ∧ dot n r r≤radius^2)

theorem checkTrialResidualSound (n : Nat) (M : Mat) (s : Rat) (f x y : Vec) (radius : Rat)
    (hs : 0<s) (hp : PSD n M) (hx : ∀ i<n,applyShift n M s x i=f i)
    (h : checkTrialResidual n M s f y radius=true) :
    dot n (smul s (sub x y)) (smul s (sub x y))≤radius^2 := by
  have hc : 0≤radius ∧ dot n (sub f (applyShift n M s y)) (sub f (applyShift n M s y))≤radius^2 := by
    unfold checkTrialResidual at h
    exact of_decide_eq_true h
  have h1:=normalizedInverseError n M s f x y hs hp hx
  grind

#print axioms allLtTrue
#print axioms checkShapeSound
#print axioms checkFactorSound
#print axioms checkLoewnerSound
#print axioms checkRadiusSound
#print axioms checkActualIntervalSound
#print axioms checkComplexFactorSound
#print axioms checkShiftInverseSound
#print axioms checkTrialResidualSound
end LQG.Canonical.CubicDustExecutableAudit
