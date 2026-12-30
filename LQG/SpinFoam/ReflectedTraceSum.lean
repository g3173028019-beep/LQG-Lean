import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/-! Finite Weyl-folded magnetic trace at n=2j, counting the central
weight once precisely when n is even. This bookkeeping lets both moving
ends be compared at fixed distances k on a common summation domain. -/
namespace LQG.SpinFoam.Magnetic
open Finset
noncomputable section

def foldedTerm (n k:ℕ)(a:ℕ→ℝ):ℝ:=(if 2*k≤n then a k else 0)+(if 2*k<n then a k else 0)
theorem folded_trace (n:ℕ)(a:ℕ→ℝ)(S:∀k≤n,a (n-k)=a k):
    (∑' k:ℕ,foldedTerm n k a)=∑k∈range (n+1),a k:=by
  have outside(k:ℕ)(h:k∉range (n+1)):foldedTerm n k a=0:=by
    have h':n<k:=by simpa using h
    simp [foldedTerm,show ¬2*k≤n by omega,show ¬2*k<n by omega]
  rw [tsum_eq_sum outside]
  rw [←Fin.sum_univ_eq_sum_range (fun k=>foldedTerm n k a),←Fin.sum_univ_eq_sum_range a]
  let L(i:Fin (n+1)):=if 2*i.val<n then a i.val else 0
  let R(i:Fin (n+1)):=if n<2*i.val then a i.val else 0
  have W(i:Fin (n+1)):L i.rev=R i:=by
    have le:i.val≤n:=by omega
    have val:i.rev.val=n-i.val:=by simp [Fin.rev]
    unfold L R;rw [val,S _ le]
    by_cases h:n<2*i.val
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  have eq:(∑i:Fin (n+1),L i)=∑i:Fin (n+1),R i:=by
    rw [←Equiv.sum_comp (Fin.revPerm (n:=n+1)) L]
    apply sum_congr rfl;intro i _;exact W i
  change _=∑i:Fin (n+1),a i.val
  simp only [foldedTerm,sum_add_distrib]
  rw [show (∑i:Fin (n+1),if 2*i.val<n then a i.val else 0)=∑i:Fin (n+1),R i from eq,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  rcases le_or_gt (2*i.val) n with H|H <;> simp [R,H,not_lt_of_ge,not_le_of_gt]

#print axioms folded_trace
end
end LQG.SpinFoam.Magnetic
