import LQG.Canonical.CubicDustPositiveSchurSolver
import LQG.Canonical.CubicDustExecutableAudit

/-! Constructive exact-rational positive factor certificate for every
coercive symmetric finite matrix, including each positive shifted
original rectangular Gram. The factors themselves are executable,
and the previous certificate checker accepts them by theorem. -/
namespace LQG.Canonical.CubicDustConstructiveLDL
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustPositiveSchurSolver
open LQG.Canonical.CubicDustExecutableAudit
open LQG.Canonical.CubicDustFourthRootCertificate

/-- Upper factor expressing the complete finite Schur elimination. -/
def factor : Nat → Mat → Mat
  | 0, _ => fun _ _=>0
  | n+1, M => fun i j=>
    if i=0 then
      if j=0 then 1 else col M (j-1)/pivot M
    else
      if j=0 then 0 else factor n (schur M) (i-1) (j-1)

/-- Ordered actual positive pivots arising from the recursive Schur
complement (not eigenvalues of a numerically truncated Gram). -/
def weights : Nat → Mat → Vec
  | 0, _ => fun _=>0
  | n+1, M => fun i=>if i=0 then pivot M else weights n (schur M) (i-1)

theorem factor00 (n : Nat) (M : Mat) : factor (n+1) M 0 0=1 := by simp [factor]
theorem factor0succ (n : Nat) (M : Mat) (j : Nat) :
    factor (n+1) M 0 (j+1)=col M j/pivot M := by simp [factor]
theorem factorSucc0 (n : Nat) (M : Mat) (i : Nat) :
    factor (n+1) M (i+1) 0=0 := by simp [factor]
theorem factorSuccSucc (n : Nat) (M : Mat) (i j : Nat) :
    factor (n+1) M (i+1) (j+1)=factor n (schur M) i j := by simp [factor]
theorem weights0 (n : Nat) (M : Mat) : weights (n+1) M 0=pivot M := by simp [weights]
theorem weightsSucc (n : Nat) (M : Mat) (i : Nat) :
    weights (n+1) M (i+1)=weights n (schur M) i := by simp [weights]

/-- Every pivot retains the original positive coercivity, even when
the matrix is very ill conditioned, and thus is strictly positive. -/
theorem weightsBound (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    ∀ i<n,s≤weights n M i := by
  induction n generalizing M with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rw [weights0]; exact pivotBound n M s hm hc
    | succ i =>
      rw [weightsSucc]
      exact ih (schur M) (schurSym n M hm) (schurCoercive n M s hs hm hc) i (by omega)

/-- Exact full entrywise factorization M=Fᵀ diag(d) F from the
recursive positive solver, not just matching one quadratic form. -/
theorem factorization (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    ∀ i<n,∀ j<n,M i j=weightedGram n (factor n M) (weights n M) i j := by
  induction n generalizing M with
  | zero => intro i hi j hj; omega
  | succ n ih =>
    have hpb:=pivotBound n M s hm hc
    have hp : pivot M≠0 := by grind
    have hsym:=schurSym n M hm
    have hco:=schurCoercive n M s hs hm hc
    intro i hi j hj
    unfold weightedGram
    rw [rsFirst]
    cases i with
    | zero =>
      cases j with
      | zero =>
        have hz : rs n (fun k=>factor (n+1) M (k+1) 0*weights (n+1) M (k+1)*factor (n+1) M (k+1) 0)=0 := by
          rw [←rsZero n]
          apply rsCongr
          intro k hk
          rw [factorSucc0]
          grind
        rw [factor00,weights0,hz]
        unfold pivot
        grind
      | succ j =>
        have hz : rs n (fun k=>factor (n+1) M (k+1) 0*weights (n+1) M (k+1)*factor (n+1) M (k+1) (j+1))=0 := by
          rw [←rsZero n]
          apply rsCongr
          intro k hk
          rw [factorSucc0]
          grind
        rw [factor00,weights0,factor0succ,hz,hm 0 (by omega) (j+1) hj]
        change col M j=1*pivot M*(col M j/pivot M)+0
        grind
    | succ i =>
      cases j with
      | zero =>
        have hz : rs n (fun k=>factor (n+1) M (k+1) (i+1)*weights (n+1) M (k+1)*factor (n+1) M (k+1) 0)=0 := by
          rw [←rsZero n]
          apply rsCongr
          intro k hk
          rw [factorSucc0]
          grind
        rw [factor0succ,weights0,factor00,hz]
        change col M i=(col M i/pivot M)*pivot M*1+0
        grind
      | succ j =>
        have he : rs n (fun k=>factor (n+1) M (k+1) (i+1)*weights (n+1) M (k+1)*factor (n+1) M (k+1) (j+1))=
            weightedGram n (factor n (schur M)) (weights n (schur M)) i j := by
          unfold weightedGram
          apply rsCongr
          intro k hk
          rw [factorSuccSucc,weightsSucc,factorSuccSucc]
        rw [factor0succ,weights0,factor0succ,he,←ih (schur M) hsym hco i (by omega) j (by omega)]
        change tail M i j=(col M i/pivot M)*pivot M*(col M j/pivot M)+schur M i j
        unfold schur
        grind

theorem cellsOfTrue (m n : Nat) (p : Nat→Nat→Bool)
    (h : ∀ i<m,∀ j<n,p i j=true) : cells m n p=true := by
  unfold cells
  apply allLtOfTrue
  intro i hi
  exact allLtOfTrue n (p i) (h i hi)

/-- The executable exact-rational PSD checker actually accepts the
constructively generated factor data for every coercive input. -/
theorem factorCheckerComplete (n : Nat) (M : Mat) (s : Rat) (hs : 0<s)
    (hm : Sym n M) (hc : Coercive n M s) :
    checkFactor n n M (factor n M) (weights n M)=true := by
  unfold checkFactor
  have hw : allLt n (fun i=>decide (0≤weights n M i))=true := by
    apply allLtOfTrue
    intro i hi
    have h0:=weightsBound n M s hs hm hc i hi
    exact decide_eq_true (show 0≤weights n M i by grind)
  have hf : cells n n (fun i j=>decide (M i j=weightedGram n (factor n M) (weights n M) i j))=true := by
    apply cellsOfTrue
    intro i hi j hj
    exact decide_eq_true (factorization n M s hs hm hc i hi j hj)
  rw [hw,hf]
  rfl

/-- Any genuine finite positive Gram plus strictly positive node
shift has a constructive exact positive factor accepted by checker. -/
theorem shiftedGramCertificate (m n : Nat) (A : Mat) (s : Rat) (hs : 0<s) :
    checkFactor n n (shiftMatrix (gram m A) s)
      (factor n (shiftMatrix (gram m A) s))
      (weights n (shiftMatrix (gram m A) s))=true := by
  apply factorCheckerComplete n _ s hs
  · exact shiftSym n _ s (gramSym m n A)
  · exact shiftCoercive n _ s (gramPSD m n A)

#print axioms weightsBound
#print axioms factorization
#print axioms factorCheckerComplete
#print axioms shiftedGramCertificate
end LQG.Canonical.CubicDustConstructiveLDL
