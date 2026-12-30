import LQG.Canonical.CubicDustFourthRootCertificate

/-! A constructive arbitrary-dimensional exact rational solver for
strictly shifted positive finite audit matrices. Schur complements
preserve coercivity and every recursive pivot is truly positive.
The solver is proved to satisfy all declared finite row equations. -/
namespace LQG.Canonical.CubicDustPositiveSchurSolver
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFourthRootCertificate

def Coercive (n : Nat) (M : Mat) (s : Rat) : Prop :=
  ∀ x : Vec,s*dot n x x≤quad n M x

def prepend (a : Rat) (x : Vec) : Vec := fun i=>if i=0 then a else x (i-1)
def pivot (M : Mat) : Rat := M 0 0
def col (M : Mat) : Vec := fun i=>M (i+1) 0
def tail (M : Mat) : Mat := fun i j=>M (i+1) (j+1)
def schur (M : Mat) : Mat := fun i j=>tail M i j-col M i*col M j/pivot M

def tailRhs (M : Mat) (f : Vec) : Vec := fun i=>f (i+1)-col M i*f 0/pivot M

theorem rsFirst (n : Nat) (f : Vec) : rs (n+1) f=f 0+rs n (fun i=>f (i+1)) := by
  induction n with
  | zero => change 0+f 0=f 0+0; grind
  | succ n ih =>
    change rs (n+1) f+f (n+1)=f 0+(rs n (fun i=>f (i+1))+f (n+1))
    rw [ih]
    grind

theorem prependZero (a : Rat) (x : Vec) : prepend a x 0=a := by simp [prepend]
theorem prependSucc (a : Rat) (x : Vec) (i : Nat) : prepend a x (i+1)=x i := by
  simp [prepend]

theorem prependDot (n : Nat) (a b : Rat) (x y : Vec) :
    dot (n+1) (prepend a x) (prepend b y)=a*b+dot n x y := by
  unfold dot
  rw [rsFirst]
  simp [prependZero,prependSucc]

theorem headAction (n : Nat) (M : Mat) (h : Sym (n+1) M) (a : Rat) (x : Vec) :
    mv (n+1) M (prepend a x) 0=pivot M*a+dot n (col M) x := by
  unfold mv pivot dot col
  rw [rsFirst,prependZero]
  have he : rs n (fun i=>M 0 (i+1)*prepend a x (i+1))=rs n (fun i=>M (i+1) 0*x i) := by
    apply rsCongr
    intro i hi
    rw [prependSucc,h 0 (by omega) (i+1) (by omega)]
  rw [he]

theorem tailAction (n : Nat) (M : Mat) (a : Rat) (x : Vec) (i : Nat) :
    mv (n+1) M (prepend a x) (i+1)=col M i*a+mv n (tail M) x i := by
  unfold mv col tail
  rw [rsFirst,prependZero]
  have he : rs n (fun j=> M (i+1) (j+1)*prepend a x (j+1))=
      rs n (fun j=>M (i+1) (j+1)*x j) := by
    apply rsCongr
    intro j hj
    rw [prependSucc]
  rw [he]

theorem dotAddL (n : Nat) (x y z : Vec) : dot n (add x y) z=dot n x z+dot n y z := by
  rw [dotComm n (add x y) z,dotAddR,dotComm n z x,dotComm n z y]

/-- Exact quadratic block expansion, preserving the true off-diagonal
coefficient and all shifted finite coordinates. -/
theorem blockQuad (n : Nat) (M : Mat) (h : Sym (n+1) M) (a : Rat) (x : Vec) :
    quad (n+1) M (prepend a x)=pivot M*a^2+2*a*dot n (col M) x+quad n (tail M) x := by
  unfold quad dot
  rw [rsFirst,prependZero,headAction n M h]
  have he : rs n (fun i=>prepend a x (i+1)*mv (n+1) M (prepend a x) (i+1))=
      dot n x (add (smul a (col M)) (mv n (tail M) x)) := by
    unfold dot add smul
    apply rsCongr
    intro i hi
    rw [prependSucc,tailAction n M a x i]
    grind
  rw [he,dotAddR,dotScaleR,dotComm n x (col M)]
  unfold dot
  grind

theorem schurAction (n : Nat) (M : Mat) (x : Vec) (i : Nat) :
    mv n (schur M) x i=mv n (tail M) x i-(col M i/pivot M)*dot n (col M) x := by
  unfold mv schur dot
  rw [←rsScale,←rsSub]
  apply rsCongr
  intro j hj
  grind

theorem schurQuad (n : Nat) (M : Mat) (x : Vec) :
    quad n (schur M) x=quad n (tail M) x-(dot n (col M) x)^2/pivot M := by
  unfold quad
  have he : ∀ i<n, mv n (schur M) x i=
      sub (mv n (tail M) x) (smul (dot n (col M) x/pivot M) (col M)) i := by
    intro i hi
    rw [schurAction]
    unfold sub smul
    grind
  rw [dotCongrR n x _ _ he,dotSubR,dotScaleR,dotComm n x (col M)]
  grind

/-- Schur completion of the square. The positive pivot will be
proved, not assumed by the recursive solver. -/
theorem blockCompletion (n : Nat) (M : Mat) (hm : Sym (n+1) M)
    (hp : pivot M≠0) (a : Rat) (x : Vec) :
    quad (n+1) M (prepend a x)=
      pivot M*(a+dot n (col M) x/pivot M)^2+quad n (schur M) x := by
  rw [blockQuad n M hm,schurQuad]
  grind

theorem pivotBound (n : Nat) (M : Mat) (s : Rat) (hM : Sym (n+1) M)
    (hc : Coercive (n+1) M s) : s≤pivot M := by
  let e : Vec :=fun _=>0
  have h:=hc (prepend 1 e)
  rw [prependDot,blockQuad n M hM] at h
  have hz : dot n e e=0 := by
    unfold dot e
    have h1 : rs n (fun _=> (0:Rat)*0)=rs n (fun _=>0) := by
      apply rsCongr
      intro i hi
      grind
    rw [h1,rsZero]
  have hc0 : dot n (col M) e=0 := by
    unfold dot e
    have h1 : rs n (fun i=>col M i*0)=rs n (fun _=>0) := by
      apply rsCongr
      intro i hi
      grind
    rw [h1,rsZero]
  have hq0 : quad n (tail M) e=0 := by
    unfold quad dot e
    have h1 : rs n (fun i=>0*mv n (tail M) (fun _=>0) i)=rs n (fun _=>0) := by
      apply rsCongr
      intro i hi
      grind
    rw [h1,rsZero]
  rw [hz,hc0,hq0] at h
  grind

theorem schurSym (n : Nat) (M : Mat) (h : Sym (n+1) M) : Sym n (schur M) := by
  intro i hi j hj
  unfold schur tail
  rw [h (i+1) (by omega) (j+1) (by omega)]
  grind

/-- The Schur complement preserves at least the SAME coercivity s
of the parent finite positive matrix. This guarantees all pivots. -/
theorem schurCoercive (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym (n+1) M) (hc : Coercive (n+1) M s) : Coercive n (schur M) s := by
  have hp0:=pivotBound n M s hm hc
  have hp : pivot M≠0 := by grind
  intro x
  let a : Rat := -(dot n (col M) x/pivot M)
  have h := hc (prepend a x)
  rw [prependDot,blockCompletion n M hm hp] at h
  have hn : 0≤a*a := by
    by_cases h0 : 0≤a
    · exact Rat.mul_nonneg h0 h0
    · have h1 : 0≤ -a := by grind
      have h2:=Rat.mul_nonneg h1 h1
      grind
  have hmul:=Rat.mul_nonneg (Rat.le_of_lt hs) hn
  have he : a+dot n (col M) x/pivot M=0 := by unfold a; grind
  rw [he] at h
  grind

/-- A purely exact rational recursive solver; division uses total
Rat semantics, but the soundness proof establishes nonzero actual
pivots on all coercive symmetric inputs. -/
def solve : Nat → Mat → Vec → Vec
  | 0, _, _ => fun _=>0
  | n+1, M, f =>
    let y:=solve n (schur M) (tailRhs M f)
    prepend ((f 0-dot n (col M) y)/pivot M) y

/-- Complete block Gaussian elimination correctness for ANY real
rational symmetric strongly positive finite matrix. No solver
success condition, numerical pivot or eigenvalue is assumed. -/
theorem solveSound (n : Nat) (M : Mat) (f : Vec) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    ∀ i<n, mv n M (solve n M f) i=f i := by
  induction n generalizing M f with
  | zero => intro i hi; omega
  | succ n ih =>
    have hp0:=pivotBound n M s hm hc
    have hp : pivot M≠0 := by grind
    have hsym:=schurSym n M hm
    have hco:=schurCoercive n M s hs hm hc
    let y:=solve n (schur M) (tailRhs M f)
    let a := (f 0-dot n (col M) y)/pivot M
    have sol : ∀ i<n, mv n (schur M) y i=tailRhs M f i := by
      exact ih (schur M) (tailRhs M f) hsym hco
    intro i hi
    change mv (n+1) M (prepend a y) i=f i
    cases i with
    | zero =>
      rw [headAction n M hm]
      unfold a
      grind
    | succ i =>
      rw [tailAction]
      have h := sol i (by omega)
      rw [schurAction] at h
      unfold tailRhs at h
      unfold a
      grind

/-- The actual finite shifted Gram is coercive by the stated
positive resolvent shift, and is symmetric if its Gram is. -/
theorem shiftSym (n : Nat) (M : Mat) (s : Rat) (hm : Sym n M) : Sym n (shiftMatrix M s) := by
  intro i hi j hj
  unfold shiftMatrix matAdd diag
  rw [hm i hi j hj]
  by_cases h : i=j
  · subst j; rfl
  · have h1 : j≠i := by omega
    simp [h,h1]

theorem shiftCoercive (n : Nat) (M : Mat) (s : Rat) (hp : PSD n M) :
    Coercive n (shiftMatrix M s) s := by
  intro x
  have he : quad n (shiftMatrix M s) x=shiftedQuad n M s x := by
    unfold quad shiftedQuad
    exact dotCongrR n _ _ _ (fun i hi=>shiftMatrixAction n M s x i hi)
  rw [he]
  exact shiftedCoercive n M s hp x

theorem solvePositiveShift (n : Nat) (M : Mat) (f : Vec) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hp : PSD n M) :
    ∀ i<n, applyShift n M s (solve n (shiftMatrix M s) f) i=f i := by
  intro i hi
  rw [←shiftMatrixAction n M s _ i hi]
  exact solveSound n _ f s hs (shiftSym n M s hm) (shiftCoercive n M s hp) i hi

/-- The exact finite inverse may be constructed column by column by
this complete solver, so the earlier entrywise checker can verify it. -/
def unitVec (j : Nat) : Vec := fun i=>if i=j then 1 else 0

def inverse (n : Nat) (M : Mat) : Mat := fun i j=>solve n M (unitVec j) i

theorem inverseRight (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    ∀ i<n,∀ j<n, mm n M (inverse n M) i j=eye i j := by
  intro i hi j hj
  unfold mm inverse
  change mv n M (solve n M (unitVec j)) i=eye i j
  rw [solveSound n M (unitVec j) s hs hm hc i hi]
  rfl

theorem inversePositiveShift (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hp : PSD n M) :
    ∀ i<n,∀ j<n, mm n (shiftMatrix M s) (inverse n (shiftMatrix M s)) i j=eye i j :=
  inverseRight n _ s hs (shiftSym n M s hm) (shiftCoercive n M s hp)

#print axioms blockCompletion
#print axioms pivotBound
#print axioms schurCoercive
#print axioms solveSound
#print axioms solvePositiveShift
#print axioms inverseRight
#print axioms inversePositiveShift
end LQG.Canonical.CubicDustPositiveSchurSolver
