import LQG.Canonical.CubicDustIntervalAuditMatrix

/-! Exact finite positive fourth-root audit via positive resolvent
quadrature; the scalar integration and original operator application
are justified in the accompanying note. No floating eigenvalue is
used for the finite algebra certificates. -/
namespace LQG.Canonical.CubicDustFourthRootCertificate
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix

/-- Scalar normalized positive resolvent complement on x≥0.
The relation is written without partial division. -/
theorem resolventFracRange (x a r : Rat) (hx : 0≤x) (ha : 0<a)
    (hr : (x+a)*r=x) : 0≤r ∧ r≤1 := by
  have hd : 0<x+a := by grind
  have h0 : 0≤r := by
    by_cases h : 0≤r
    · exact h
    · have hn : 0< -r := by grind
      have hp := Rat.mul_pos hd hn
      have he : (x+a)*(-r)= -x := by grind
      rw [he] at hp
      grind
  have h1 : (x+a)*r≤(x+a)*1 := by grind
  exact ⟨h0,Rat.le_of_mul_le_mul_left h1 hd⟩

/-- Increasing the positive resolvent node decreases the actual
resolvent complement, not its inverse. -/
theorem resolventFracDecrease (x a b ra rb : Rat)
    (hx : 0≤x) (ha : 0<a) (hab : a≤b)
    (hra : (x+a)*ra=x) (hrb : (x+b)*rb=x) : rb≤ra := by
  have hb : 0<b := by grind
  have hrp := (resolventFracRange x b rb hx hb hrb).1
  have h := Rat.mul_le_mul_of_nonneg_right (show x+a≤x+b by grind) hrp
  have h2 : (x+a)*rb≤(x+a)*ra := by grind
  have hsum : 0<x+a := by grind
  exact Rat.le_of_mul_le_mul_left h2 hsum

/-- Spectral tail x/(x+a)≤x/a, cross multiplied by positive a. -/
theorem resolventFracTail (x a r : Rat) (hx : 0≤x) (ha : 0<a)
    (hr : (x+a)*r=x) : a*r≤x := by
  have hp := (resolventFracRange x a r hx ha hr).1
  have h := Rat.mul_nonneg hx hp
  grind

theorem nodeFourthMonotone (u v : Rat) (hu : 0≤u) (huv : u≤v) : u^4≤v^4 := by
  have hv : 0≤v := by grind
  have h1:=Rat.mul_le_mul_of_nonneg_left huv hu
  have h2:=Rat.mul_le_mul_of_nonneg_right huv hv
  have h3 : u^2≤v^2 := by grind
  have hn : 0≤u^2 := by have ho:=Rat.mul_nonneg hu hu; grind
  have hm : 0≤v^2 := by have ho:=Rat.mul_nonneg hv hv; grind
  have h4:=Rat.mul_le_mul_of_nonneg_left h3 hn
  have h5:=Rat.mul_le_mul_of_nonneg_right h3 hm
  grind

/-- Exact finite left/right quadrature telescoping difference. -/
theorem telescoping (n : Nat) (f : Vec) :
    rs n f-rs n (fun j=>f (j+1))=f 0-f n := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    change (rs n f+f n)-(rs n (fun j=>f (j+1))+f (n+1))=f 0-f (n+1)
    grind

theorem quadratureWidth (n : Nat) (f : Vec) (delta : Rat)
    (hd : 0≤delta) (h0 : f 0≤1) (hn : 0≤f n) :
    delta*(rs n f-rs n (fun j=>f (j+1)))≤delta := by
  rw [telescoping]
  have h := Rat.mul_le_mul_of_nonneg_left (show f 0-f n≤1 by grind) hd
  grind

/-- Any exact integrals per interval bounded by the monotone endpoints
are bounded by the corresponding finite complete quadrature sums. -/
theorem quadratureEnclosure (n : Nat) (f pieces : Vec) (delta : Rat)
    (h : ∀ j<n, delta*f (j+1)≤pieces j ∧ pieces j≤delta*f j) :
    delta*rs n (fun j=>f (j+1))≤rs n pieces ∧ rs n pieces≤delta*rs n f := by
  rw [←rsScale,←rsScale]
  exact ⟨rsMono _ _ _ (fun i hi=>(h i hi).1),rsMono _ _ _ (fun i hi=>(h i hi).2)⟩

/-- Finite matrix multiplication at the declared contracted dimension. -/
def mm (n : Nat) (A B : Mat) : Mat := fun i j=>rs n (fun k=>A i k*B k j)
def eye : Mat := diag (fun _=>1)

theorem compositionAction (n : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    mv n (mm n A B) x i=mv n A (mv n B x) i := by
  unfold mv mm
  calc
    _ = rs n (fun j=>rs n (fun k=>(A i k*B k j)*x j)) := by
      apply rsCongr
      intro j hj
      rw [show rs n (fun k=>A i k*B k j)*x j=x j*rs n (fun k=>A i k*B k j) by grind,←rsScale]
      apply rsCongr
      intro k hk
      grind
    _ = rs n (fun k=>rs n (fun j=>(A i k*B k j)*x j)) := rsSwap n n _
    _ = rs n (fun k=>A i k*rs n (fun j=>B k j*x j)) := by
      apply rsCongr
      intro k hk
      rw [←rsScale]
      apply rsCongr
      intro j hj
      grind

theorem eyeAction (n : Nat) (x : Vec) (i : Nat) (hi : i<n) : mv n eye x i=x i := by
  unfold eye
  rw [diagAction n _ _ i hi]
  grind

theorem mvAddMat (n : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    mv n (matAdd A B) x i=mv n A x i+mv n B x i := by
  unfold mv matAdd
  rw [←rsAdd]
  apply rsCongr
  intro j hj
  grind

def shiftMatrix (A : Mat) (s : Rat) : Mat := matAdd A (diag (fun _=>s))

theorem shiftMatrixAction (n : Nat) (A : Mat) (s : Rat) (x : Vec) (i : Nat) (hi : i<n) :
    mv n (shiftMatrix A s) x i=applyShift n A s x i := by
  unfold shiftMatrix applyShift add smul
  rw [mvAddMat,diagAction n _ _ i hi]

/-- A computed entrywise finite right inverse is a rigorous shifted
resolvent solution on every declared finite source vector. -/
theorem verifiedInverse (n : Nat) (A Y : Mat) (s : Rat)
    (h : ∀ i<n,∀ j<n, mm n (shiftMatrix A s) Y i j=eye i j) (f : Vec) :
    ∀ i<n, applyShift n A s (mv n Y f) i=f i := by
  intro i hi
  rw [←shiftMatrixAction n A s (mv n Y f) i hi,←compositionAction]
  have h1 : mv n (mm n (shiftMatrix A s) Y) f i=mv n eye f i := by
    unfold mv
    apply rsCongr
    intro j hj
    rw [h i hi j hj]
  rw [h1,eyeAction n f i hi]

/-- Verified finite residual gives true Euclidean inverse error.
The square of the positive shift is essential. -/
theorem inverseResidualNorm (n : Nat) (M : Mat) (s : Rat) (f x y : Vec)
    (hs : 0<s) (hp : PSD n M)
    (solve : ∀ i<n, applyShift n M s x i=f i) :
    s^2*dot n (sub x y) (sub x y)≤
      dot n (sub f (applyShift n M s y)) (sub f (applyShift n M s y)) := by
  have hR:=residualCertificate n M s f x y hs hp solve
  have hC:=shiftedCoercive n M s hp (sub x y)
  have h:=Rat.mul_le_mul_of_nonneg_left hC (Rat.le_of_lt hs)
  grind

/-- Error of the normalized resolvent complement is exactly paid by
the genuine finite residual, not an unstable inverse eigenvalue. -/
theorem normalizedInverseError (n : Nat) (M : Mat) (s : Rat) (f x y : Vec)
    (hs : 0<s) (hp : PSD n M)
    (solve : ∀ i<n, applyShift n M s x i=f i) :
    dot n (smul s (sub x y)) (smul s (sub x y))≤
      dot n (sub f (applyShift n M s y)) (sub f (applyShift n M s y)) := by
  rw [dotScaleL,dotScaleR]
  have h:=inverseResidualNorm n M s f x y hs hp solve
  grind

#print axioms resolventFracRange
#print axioms resolventFracDecrease
#print axioms resolventFracTail
#print axioms nodeFourthMonotone
#print axioms telescoping
#print axioms quadratureWidth
#print axioms quadratureEnclosure
#print axioms verifiedInverse
#print axioms inverseResidualNorm
#print axioms normalizedInverseError
end LQG.Canonical.CubicDustFourthRootCertificate
