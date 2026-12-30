import LQG.Canonical.CubicDustConstructiveLDL

/-! Exact finite matrix Loewner calculus for the rational shifted
resolvents in the positive 1/4-root certificate. No finite eigenvalue
routine or matrix-order premise is silently assumed. -/
namespace LQG.Canonical.CubicDustMatrixQuadrature
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate
open LQG.Canonical.CubicDustPositiveSchurSolver

def Loewner (n : Nat) (A B : Mat) : Prop := ∀ x : Vec,quad n A x≤quad n B x

def scaleMat (c : Rat) (M : Mat) : Mat := fun i j=>c*M i j

theorem scaleQuad (n : Nat) (c : Rat) (M : Mat) (x : Vec) :
    quad n (scaleMat c M) x=c*quad n M x := by
  rw [entriesQuad,entriesQuad,←rsScale]
  apply rsCongr
  intro i hi
  rw [←rsScale]
  apply rsCongr
  intro j hj
  unfold scaleMat
  grind

theorem scaleSym (n : Nat) (c : Rat) (M : Mat) (h : Sym n M) : Sym n (scaleMat c M) := by
  intro i hi j hj
  unfold scaleMat
  rw [h i hi j hj]

theorem scalePSD (n : Nat) (c : Rat) (M : Mat) (hc : 0≤c) (hm : PSD n M) : PSD n (scaleMat c M) := by
  intro x
  rw [scaleQuad]
  exact Rat.mul_nonneg hc (hm x)

theorem eyeQuad (n : Nat) (x : Vec) : quad n eye x=dot n x x := by
  unfold quad
  exact dotCongrR n _ _ _ (fun i hi=>eyeAction n x i hi)

theorem eyeSym (n : Nat) : Sym n eye := by
  intro i hi j hj
  unfold eye diag
  by_cases h : i=j
  · subst j; rfl
  · have hn : j≠i := by omega
    simp [h,hn]

theorem eyeCoercive (n : Nat) : Coercive n eye 1 := by
  intro x
  rw [eyeQuad]
  grind

theorem inverseAction (n : Nat) (M : Mat) (x : Vec) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    ∀ i<n,mv n M (mv n (inverse n M) x) i=x i := by
  intro i hi
  rw [←compositionAction]
  have he : mv n (mm n M (inverse n M)) x i=mv n eye x i := by
    unfold mv
    apply rsCongr
    intro j hj
    rw [inverseRight n M s hs hm hc i hi j hj]
  rw [he,eyeAction n x i hi]

theorem inversePSD (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) : PSD n (inverse n M) := by
  intro f
  let y:=mv n (inverse n M) f
  have he:=inverseAction n M f s hs hm hc
  have hq : quad n M y=dot n f y := by
    unfold quad
    rw [dotCongrR n y _ f he,dotComm]
  have h0:=hc y
  have hp:=Rat.mul_nonneg (Rat.le_of_lt hs) (normSqPos n y)
  change 0≤dot n f y
  grind

/-- True finite positive matrix inverse reverses Loewner order.
Proof is the already verified exact finite variational principle. -/
theorem inverseLoewner (n : Nat) (A B : Mat) (sa sb : Rat)
    (ha : 0<sa) (hb : 0<sb)
    (hsa : Sym n A) (hsb : Sym n B)
    (hca : Coercive n A sa) (hcb : Coercive n B sb)
    (ord : Loewner n B A) : Loewner n (inverse n A) (inverse n B) := by
  intro f
  let x:=mv n (inverse n A) f
  let y:=mv n (inverse n B) f
  have hx:=inverseAction n A f sa ha hsa hca
  have hy:=inverseAction n B f sb hb hsb hcb
  have hA : quad n A x=dot n f x := by
    unfold quad
    rw [dotCongrR n x _ f hx,dotComm]
  have hOrd := ord x
  have hVar := variationalMaximum n B hsb (fun z=>Rat.le_trans
      (Rat.mul_nonneg (Rat.le_of_lt hb) (normSqPos n z)) (hcb z)) f x y hy
  change dot n f x≤dot n f y
  grind

theorem eyeInverseQuad (n : Nat) (f : Vec) : quad n (inverse n eye) f=dot n f f := by
  have h:=inverseAction n eye f 1 (by decide) (eyeSym n) (eyeCoercive n)
  unfold quad
  apply dotCongrR
  intro i hi
  have h0:=h i hi
  rw [eyeAction n _ i hi] at h0
  exact h0

/-- The normalized shifted matrix I+S/a for positive node a. -/
def normNode (S : Mat) (a : Rat) : Mat := shiftMatrix (scaleMat (1/a) S) 1

def nodeInv (n : Nat) (S : Mat) (a : Rat) : Mat := inverse n (normNode S a)
def node (n : Nat) (S : Mat) (a : Rat) : Mat := matSub eye (nodeInv n S a)

theorem invRatNonneg (a : Rat) (ha : 0<a) : 0≤1/a := by
  have hp:=Rat.inv_pos.mpr ha
  grind

theorem invRatOrder (a b : Rat) (ha : 0<a) (hab : a≤b) : 1/b≤1/a := by
  have hb : 0<b := by grind
  have hp:=Rat.mul_pos ha hb
  have hi:=Rat.inv_pos.mpr hp
  have h:=Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hi)
  grind

theorem nodeSym (n : Nat) (S : Mat) (a : Rat) (hm : Sym n S) : Sym n (normNode S a) :=
  shiftSym n _ 1 (scaleSym n _ S hm)

theorem nodeCoercive (n : Nat) (S : Mat) (a : Rat) (ha : 0<a) (hp : PSD n S) :
    Coercive n (normNode S a) 1 :=
  shiftCoercive n _ 1 (scalePSD n _ S (invRatNonneg a ha) hp)

theorem nodeMatrixQuad (n : Nat) (S : Mat) (a : Rat) (f : Vec) :
    quad n (normNode S a) f=quad n S f/a+dot n f f := by
  unfold normNode shiftMatrix
  rw [quadAdd,scaleQuad,diagQuad]
  unfold dot
  have h : rs n (fun i=>(1:Rat)*(f i*f i))=rs n (fun i=>f i*f i) := by
    apply rsCongr
    intro i hi
    grind
  rw [h]
  grind

/-- The exactly computed finite node F_a=I−(I+S/a)^−1 is PSD. -/
theorem nodePSD (n : Nat) (S : Mat) (a : Rat) (ha : 0<a) (hm : Sym n S) (hp : PSD n S) :
    PSD n (node n S a) := by
  have hOrder : Loewner n eye (normNode S a) := by
    intro f
    rw [eyeQuad]
    have h0:=nodeCoercive n S a ha hp f
    grind
  have hInv:=inverseLoewner n (normNode S a) eye 1 1 (by decide) (by decide)
      (nodeSym n S a hm) (eyeSym n) (nodeCoercive n S a ha hp) (eyeCoercive n) hOrder
  intro f
  have h:=hInv f
  rw [eyeInverseQuad] at h
  unfold node nodeInv
  rw [quadSubMat,eyeQuad]
  grind

/-- The same node is bounded above by the exact identity matrix. -/
theorem nodeContraction (n : Nat) (S : Mat) (a : Rat) (ha : 0<a) (hm : Sym n S) (hp : PSD n S) :
    Loewner n (node n S a) eye := by
  have hI:=inversePSD n (normNode S a) 1 (by decide) (nodeSym n S a hm) (nodeCoercive n S a ha hp)
  intro f
  have h := hI f
  unfold node nodeInv
  rw [quadSubMat]
  grind

/-- Increasing the positive node decreases the actual finite
rational matrix-valued resolvent complement in Loewner order. -/
theorem nodeDecrease (n : Nat) (S : Mat) (a b : Rat) (ha : 0<a) (hab : a≤b)
    (hm : Sym n S) (hp : PSD n S) : Loewner n (node n S b) (node n S a) := by
  have hb : 0<b := by grind
  have hOrd : Loewner n (normNode S b) (normNode S a) := by
    intro f
    rw [nodeMatrixQuad,nodeMatrixQuad]
    have h1:=Rat.mul_le_mul_of_nonneg_right (invRatOrder a b ha hab) (hp f)
    grind
  have hi:=inverseLoewner n (normNode S a) (normNode S b) 1 1 (by decide) (by decide)
    (nodeSym n S a hm) (nodeSym n S b hm) (nodeCoercive n S a ha hp) (nodeCoercive n S b hb hp) hOrd
  intro f
  have h:=hi f
  unfold node nodeInv
  rw [quadSubMat,quadSubMat]
  grind

/-- Node tail bound: a F_a≤S. It follows from the original verified
finite variational trial f for the normalized resolvent itself. -/
theorem nodeTail (n : Nat) (S : Mat) (a : Rat) (ha : 0<a)
    (hm : Sym n S) (hp : PSD n S) : Loewner n (scaleMat a (node n S a)) S := by
  intro f
  let y:=mv n (inverse n (normNode S a)) f
  have hy:=inverseAction n (normNode S a) f 1 (by decide) (nodeSym n S a hm) (nodeCoercive n S a ha hp)
  have hP : PSD n (normNode S a) := by
    intro x
    have h0:=nodeCoercive n S a ha hp x
    have h1:=normSqPos n x
    grind
  have h:=variationalMaximum n (normNode S a) (nodeSym n S a hm) hP f f y hy
  rw [nodeMatrixQuad] at h
  change 2*dot n f f-(quad n S f/a+dot n f f)≤quad n (inverse n (normNode S a)) f at h
  unfold node nodeInv
  rw [scaleQuad,quadSubMat,eyeQuad]
  have h1:=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt ha)
  have hc : a*(quad n S f/a)=quad n S f := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt ha)
  grind

/-- Actual finite sum of matrices and its exact quadratic form. -/
def matrixSum (m : Nat) (M : Nat→Mat) : Mat := fun i j=>rs m (fun k=>M k i j)

theorem matrixSumQuad (m n : Nat) (M : Nat→Mat) (x : Vec) :
    quad n (matrixSum m M) x=rs m (fun k=>quad n (M k) x) := by
  rw [entriesQuad]
  unfold matrixSum
  calc
    _ = rs n (fun i=>rs n (fun j=>rs m (fun k=>M k i j*x i*x j))) := by
      apply rsCongr
      intro i hi
      apply rsCongr
      intro j hj
      rw [show rs m (fun k=>M k i j)*x i*x j=(x i*x j)*rs m (fun k=>M k i j) by grind,←rsScale]
      apply rsCongr
      intro k hk
      grind
    _ = rs n (fun i=>rs m (fun k=>rs n (fun j=>M k i j*x i*x j))) := by
      apply rsCongr
      intro i hi
      exact rsSwap n m _
    _ = rs m (fun k=>rs n (fun i=>rs n (fun j=>M k i j*x i*x j))) := rsSwap n m _
    _ = _ := by
      apply rsCongr
      intro k hk
      rw [entriesQuad]

def quadLeft (m : Nat) (M : Nat→Mat) (delta : Rat) := scaleMat delta (matrixSum m M)
def quadRight (m : Nat) (M : Nat→Mat) (delta : Rat) := scaleMat delta (matrixSum m (fun j=>M (j+1)))

/-- The exact matrix left/right quadrature gap is Δ(M₀−M_m),
not a sum of independent uncertain node gaps. -/
theorem matrixQuadratureGap (m n : Nat) (M : Nat→Mat) (delta : Rat) (x : Vec) :
    quad n (quadLeft m M delta) x-quad n (quadRight m M delta) x=
      delta*(quad n (M 0) x-quad n (M m) x) := by
  unfold quadLeft quadRight
  rw [scaleQuad,scaleQuad,matrixSumQuad,matrixSumQuad]
  have h:=telescoping m (fun j=>quad n (M j) x)
  grind

theorem matrixQuadratureWidth (m n : Nat) (M : Nat→Mat) (delta : Rat)
    (hd : 0≤delta) (hFirst : Loewner n (M 0) eye) (hLast : PSD n (M m)) :
    Loewner n (matSub (quadLeft m M delta) (quadRight m M delta)) (scaleMat delta eye) := by
  intro x
  rw [quadSubMat,matrixQuadratureGap,scaleQuad]
  have h1:=hFirst x
  have h2:=hLast x
  exact Rat.mul_le_mul_of_nonneg_left (by grind) hd

/-- Any genuine interval-integral matrices bracketed by each adjacent
pair of monotone node matrices have the corresponding total Loewner
quadrature bounds. This is purely finite matrix algebra. -/
theorem matrixQuadratureEnclosure (m n : Nat) (M pieces : Nat→Mat) (delta : Rat)
    (h : ∀ j<m,Loewner n (scaleMat delta (M (j+1))) (pieces j) ∧
      Loewner n (pieces j) (scaleMat delta (M j))) :
    Loewner n (quadRight m M delta) (matrixSum m pieces) ∧
    Loewner n (matrixSum m pieces) (quadLeft m M delta) := by
  constructor
  · intro x
    unfold quadRight
    rw [scaleQuad,matrixSumQuad,matrixSumQuad,←rsScale]
    apply rsMono
    intro j hj
    have h1:=(h j hj).1 x
    rw [scaleQuad] at h1
    exact h1
  · intro x
    unfold quadLeft
    rw [matrixSumQuad,scaleQuad,matrixSumQuad,←rsScale]
    apply rsMono
    intro j hj
    have h1:=(h j hj).2 x
    rw [scaleQuad] at h1
    exact h1

#print axioms inversePSD
#print axioms inverseLoewner
#print axioms nodePSD
#print axioms nodeContraction
#print axioms nodeDecrease
#print axioms nodeTail
#print axioms matrixSumQuad
#print axioms matrixQuadratureGap
#print axioms matrixQuadratureWidth
#print axioms matrixQuadratureEnclosure
end LQG.Canonical.CubicDustMatrixQuadrature
