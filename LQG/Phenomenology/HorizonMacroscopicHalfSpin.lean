import LQG.Phenomenology.HorizonHalfSpinFusion
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Exact growing-level conformal-block count for a half-spin horizon
For 2n individually labeled spin-half punctures and k≥n the upper fusion
wall never removes a *closed* path. The lower wall remains physical. Its
ballot subtraction, proved here by the actual fusion recursion, gives
the Catalan rather than the central binomial coefficient.
-/
namespace LQG.Phenomenology.Horizon
open scoped BigOperators

def prevChoose (n:ℕ) : ℕ→ℕ
  | 0=>0
  | m+1=>n.choose m

theorem prev_pascal (n m:ℕ) : prevChoose (n+1) (m+1)=n.choose m+prevChoose n m := by
  cases m with
  | zero=>simp [prevChoose]
  | succ m=>simp [prevChoose,Nat.choose_succ_succ,add_comm]

theorem ordinary_top (n : ℕ) : ordinary n n=1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [ordinary,ih,ordinary_unreachable (by omega : n<n+2)]

theorem ordinary_ballot (n:ℕ) : ∀m j:ℕ,n=2*m+j → ordinary n j+prevChoose n m=n.choose m := by
  induction n with
  | zero=>
    intro m j hh
    have hm:m=0:=by omega
    have hj:j=0:=by omega
    subst m j;rfl
  | succ n ih=>
    intro m j he
    cases m with
    | zero=>
      have hj:j=n+1:=by omega
      subst j;simp [ordinary_top,prevChoose]
    | succ m=>
      rw [prev_pascal,Nat.choose_succ_succ]
      cases j with
      | zero=>
        have hn:n=2*m+1:=by omega
        have hh:=ih m 1 hn
        have hsym:n.choose (m+1)=n.choose m := hn ▸ Nat.choose_symm_half m
        change ordinary n 1+(n.choose m+prevChoose n m)=n.choose m+n.choose (m+1)
        omega
      | succ j=>
        have h1:=ih (m+1) j (by omega)
        have h2:=ih m (j+2) (by omega)
        change ordinary n j+prevChoose n (m+1)=n.choose (m+1) at h1
        simp only [prevChoose] at h1
        change ordinary n j+ordinary n (j+2)+(n.choose m+prevChoose n m)=n.choose m+n.choose (m+1)
        omega

theorem ordinary_vacuum_catalan (n : ℕ) : ordinary (2*n) 0=catalan n := by
  cases n with
  | zero=>simp [ordinary,catalan_zero]
  | succ n=>
    let N:=2*(n+1)
    have h:=ordinary_ballot N (n+1) 0 (by simp [N])
    simp only [prevChoose] at h
    have hratio:=Nat.choose_succ_right_eq N n
    rw [show N-n=n+2 by dsimp [N];omega] at hratio
    have hcat:=succ_mul_catalan_eq_centralBinom (n+1)
    change (n+1+1)*catalan (n+1)=N.choose (n+1) at hcat
    have he : (n+2)*ordinary N 0=(n+2)*catalan (n+1):=by
      calc (n+2)*ordinary N 0=(n+2)*(ordinary N 0+N.choose n)-(n+2)*(N.choose n):=by
              rw [Nat.mul_add];omega
           _=(n+2)*(N.choose (n+1))-(n+2)*(N.choose n):=by rw [h]
           _=N.choose (n+1):=by
              rw [mul_comm (n+2) (N.choose n),←hratio,show (n+2)*N.choose (n+1)=N.choose (n+1)+N.choose (n+1)*(n+1) by ring,Nat.add_sub_cancel]
           _=(n+2)*catalan (n+1):=hcat.symm
    exact Nat.eq_of_mul_eq_mul_left (by omega) he

/-- No thermodynamic approximation in the identification of dimension. -/
theorem growing_level_catalan {k n:ℕ} (h:n≤k) : channels k (2*n) 0=catalan n :=
  (vacuum_cutoff_threshold k n h).1.trans (ordinary_vacuum_catalan n)

end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.growing_level_catalan
