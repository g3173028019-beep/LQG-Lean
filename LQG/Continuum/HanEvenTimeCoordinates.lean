import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
/-! Explicit two-slab reflection of the physical periodic clock
Z/(2(k+1)). The two crossing seams include the clock wrap, not an
open-boundary approximation. -/
namespace LQG.Continuum.HanReflect
open Finset
abbrev Clock (k:ℕ):=ZMod ((k+1)+(k+1))
def splitClock (k:ℕ):Fin (k+1)⊕Fin (k+1) ≃ Clock k:=
 (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
def lo (k:ℕ)(i:Fin (k+1)):Clock k:=splitClock k (.inl i)
def hi (k:ℕ)(i:Fin (k+1)):Clock k:=splitClock k (.inr i)
theorem lo_val (k:ℕ)(i:Fin (k+1)):(lo k i).val=i.val:=rfl
theorem hi_val (k:ℕ)(i:Fin (k+1)):(hi k i).val=k+1+(k-i.val):=by change k+1+((k+1)-(i.val+1))=k+1+(k-i.val);omega
theorem lo_advance (k:ℕ)(i:Fin k):lo k i.castSucc+1=lo k i.succ:=by
  apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (by omega),lo_val,lo_val]
  change (i.val+1)%((k+1)+(k+1))=i.val+1;apply Nat.mod_eq_of_lt;omega
theorem hi_advance (k:ℕ)(i:Fin k):hi k i.succ+1=hi k i.castSucc:=by
  apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (by omega),hi_val,hi_val]
  change (k+1+(k-(i.val+1))+1)%((k+1)+(k+1))=k+1+(k-i.val)
  rw [Nat.mod_eq_of_lt (by omega)];omega
theorem far_seam (k:ℕ):lo k (Fin.last k)+1=hi k (Fin.last k):=by
  apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (by omega),lo_val,hi_val,Fin.val_last,Nat.sub_self,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
theorem wrap_seam (k:ℕ):hi k 0+1=lo k 0:=by
  apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (by omega),hi_val,lo_val,Fin.val_zero,Nat.sub_zero]
  rw [show k+1+k+1=(k+1)+(k+1) by omega,Nat.mod_self]
theorem split_clock_product {M:Type*}[CommMonoid M](k:ℕ)(f:Clock k→M):
 (∏t,f t)=(∏i,f (lo k i))*(∏i,f (hi k i)):=by
  rw [←Equiv.prod_comp (splitClock k) f,Fintype.prod_sum_type];rfl
end LQG.Continuum.HanReflect
