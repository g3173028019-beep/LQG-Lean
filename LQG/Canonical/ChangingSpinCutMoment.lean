import LQG.Canonical.ChangingSpinPowerFront
/-! A sharp *return* bound for the physical symmetric word-tree matrix.
The time-n amplitude at word p is exact inside the space-time diamond
n+|p|≤2M+1 for a depth-M Dirichlet section. At n=2M+2 its root return
loses exactly the sum of squared geodesic amplitudes to layer M+1,
independent of the Lorentzian diagonal. These are closed walk amplitudes
(i.e. spectral *moments*), not probabilities for a classical walk. -/
namespace LQG.Canonical.HistoryPower
open Lean.Grind
private theorem za {K:Type} [Semiring K] (x:K) : 0+x=x := by rw [Semiring.add_comm,Semiring.add_zero]
local instance {K:Type} [Semiring K] : Std.Associative (α:=K) (·+·) := ⟨Semiring.add_assoc⟩
local instance {K:Type} [Semiring K] : Std.Commutative (α:=K) (·+·) := ⟨Semiring.add_comm⟩
local instance {K:Type} [CommSemiring K] : Std.Associative (α:=K) (·*·) := ⟨Semiring.mul_assoc⟩
local instance {K:Type} [CommSemiring K] : Std.Commutative (α:=K) (·*·) := ⟨CommSemiring.mul_comm⟩
section Diamond
variable {K : Type} [Semiring K] (d : Word→K) (a : Word→Bool→K)
theorem diamond (M n : Nat) (p : Word) (h : n+p.length≤2*M+1) :
    dirichletWave d a M n p = wave d a n p := by
  induction n generalizing p with
  | zero => cases p <;>rfl
  | succ n ih =>
    simp only [dirichletWave]
    split
    · rename_i cut
      have p0:=ih p (by omega)
      have up:=ih (true::p) (by simp;omega)
      have dn:=ih (false::p) (by simp;omega)
      have par:incoming a (dirichletWave d a M n) p=incoming a (wave d a n) p := by
        cases p with
        | nil => rfl
        | cons b q =>
          simp only [List.length_cons] at h
          change a q b*_=a q b*_;rw [ih q (by omega)]
      simp only [wave,row,p0,up,dn,par]
    · rename_i out
      exact (outside d a Semiring.mul_zero za (n+1) p (by omega)).symm

theorem cut_returns (M n:Nat) (hn:n≤2*M+1) :
    dirichletWave d a M n []=wave d a n []:=diamond d a M n [] (by simpa)

/-- Incoming excursions from the first omitted layer, propagated directly
back toward the root. There is no stay or branch reversal before reaching
that layer or before returning on this leading missing front. -/
def spill (a:Word→Bool→K) : Nat→Word→K
  | 0,p => geodesic a p
  | k+1,p => a p true*spill a k (true::p)+a p false*spill a k (false::p)

theorem first_missing (M k:Nat) (p:Word) (h:p.length+k=M+1) :
    wave d a (M+1+k) p=dirichletWave d a M (M+1+k) p + spill a k p := by
  induction k generalizing p with
  | zero =>
    have l:p.length=M+1:=by omega
    have o:¬p.length≤M:=by omega
    rw [Nat.add_zero,dirichletWave,ite_eq_right o,za,spill,←l]
    exact first_arrival d a Semiring.mul_zero za p
  | succ k ih =>
    have cut : p.length≤M := by omega
    have u:=ih (true::p) (by simp; omega)
    have v:=ih (false::p) (by simp; omega)
    have same := diamond d a M (M+1+k) p (by omega)
    have par : incoming a (wave d a (M+1+k)) p=incoming a (dirichletWave d a M (M+1+k)) p:=by
      cases p with
      | nil => rfl
      | cons b q =>
        simp only [List.length_cons] at h
        change a q b*_=a q b*_
        rw [diamond d a M (M+1+k) q (by omega)]
    change wave d a ((M+1+k)+1) p=dirichletWave d a M ((M+1+k)+1) p+spill a (k+1) p
    simp only [wave,dirichletWave,ite_eq_left cut,row,spill]
    rw [←same,u,v,par,Semiring.left_distrib,Semiring.left_distrib]
    ac_rfl
end Diamond

section Squared
variable {K:Type} [CommSemiring K]
def squares (a:Word→Bool→K) : Nat→Word→K
  | 0,_ => 1
  | k+1,p => (a p true*a p true)*squares a k (true::p)+
      (a p false*a p false)*squares a k (false::p)

theorem factor_spill (a:Word→Bool→K) (k:Nat) (p:Word) :
    spill a k p=squares a k p*geodesic a p := by
  induction k generalizing p with
  | zero => simp only [spill,squares,Semiring.one_mul]
  | succ k ih =>
    simp only [spill,squares,ih,geodesic,Semiring.right_distrib]
    congr 1 <;> ac_rfl

theorem first_lost_return (d:Word→K) (a:Word→Bool→K) (M:Nat) :
    wave d a (2*M+2) [] = dirichletWave d a M (2*M+2) [] + squares a (M+1) [] := by
  have h:=first_missing d a M (M+1) [] (by simp)
  rw [factor_spill,geodesic,Semiring.mul_one,show M+1+(M+1)=2*M+2 by omega] at h
  exact h
end Squared
#print axioms diamond
#print axioms first_lost_return
end LQG.Canonical.HistoryPower
