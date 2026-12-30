import LQG.Kinematics.SpinCartesianFlux
import LQG.Geometry.FiniteLegLift
/-! Fierz exchange on two tensor slots of the actual spin representation. -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinDiff
open Matrix Finset
open Lightlike.SU2 (Str emb)
open LQG.Geometry.FiniteLegLift (place action)
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
abbrev dims (_i : Fin n) := Fin 2

theorem slot_is_place (i : Fin n) (a : Two) : slot i a = place dims i a := by
  ext s t
  simp only [slot_entry,place]
  split_ifs with h
  · have hprod : (∏ j ∈ univ.erase i, (1:Two) (s j) (t j)) = 1 :=
      prod_eq_one fun k hk => by simp [Matrix.one_apply,h k (mem_erase.mp hk).1]
    rw [hprod,one_mul]
  · push_neg at h
    obtain ⟨k,hki,hd⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨hki,mem_univ k⟩) (by simp [Matrix.one_apply,hd]),zero_mul]

theorem slot_action (i : Fin n) (a : Two) (v : Str n → ℂ) (s : Str n) :
    (slot i a *ᵥ v) s = ∑ c : Fin 2, a (s i) c * v (Function.update s i c) := by
  rw [slot_is_place,action]

theorem component_fierz (x y c d : Fin 2) :
    half .x x c*half .x y d+half .y x c*half .y y d+half .z x c*half .z y d =
      (if c=y then (if d=x then 1/2 else 0) else 0) -
      (if c=x then (if d=y then 1/4 else 0) else 0) := by
  fin_cases x <;> fin_cases y <;> fin_cases c <;> fin_cases d <;> apply Complex.ext <;>
    norm_num [half,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

def dotted (i j : Fin n) : Big n := slot i (half .x) * slot j (half .x) +
  slot i (half .y) * slot j (half .y) + slot i (half .z) * slot j (half .z)

private theorem two_slot {i j : Fin n} (h : i≠j) (a : Two) (v : Str n → ℂ) (s : Str n) :
    ((slot i a*slot j a) *ᵥ v) s =
    ∑ c : Fin 2, ∑ d : Fin 2, (a (s i) c * a (s j) d) * v (Function.update (Function.update s i c) j d) := by
  simp only [← Matrix.mulVec_mulVec,slot_action,Function.update_of_ne h.symm,Finset.mul_sum,mul_assoc]

private theorem cross_update {i j : Fin n} (h : i≠j) (s : Str n) :
    Function.update (Function.update s i (s j)) j (s i) = s ∘ Equiv.swap i j := by
  funext k
  by_cases ha : k=i
  · subst k; simp [Function.update_of_ne h,Equiv.swap_apply_left]
  · by_cases hb : k=j
    · subst k; simp
    · simp [Function.update_of_ne ha,Function.update_of_ne hb,Equiv.swap_apply_of_ne_of_ne ha hb]

/-- This identity on the *whole* unsymmetrized tensor space has the exchange
term; it becomes a scalar only after compression to the symmetric subspace. -/
theorem exchange_action {i j : Fin n} (h : i≠j) (v : Str n → ℂ) (s : Str n) :
    (dotted i j *ᵥ v) s = (1/2:ℂ)*v (s ∘ Equiv.swap i j) - (1/4:ℂ)*v s := by
  simp only [dotted,Matrix.add_mulVec,Pi.add_apply,two_slot h]
  simp_rw [← sum_add_distrib]
  simp_rw [← add_mul,component_fierz,sub_mul,ite_mul,zero_mul]
  simp [sum_sub_distrib,cross_update h,Function.update_eq_self]

theorem exchange_symmetric {i j : Fin n} (h : i≠j) : dotted i j * emb n = (1/4 : ℂ) • emb n := by
  ext s k
  change (dotted i j *ᵥ (fun r => emb n r k)) s = (1/4:ℂ)*emb n s k
  rw [exchange_action h]
  have hs : emb n (s ∘ Equiv.swap i j) k = emb n s k := Lightlike.SU2.isSym_emb k (Equiv.swap i j) s
  rw [hs]; ring

#print axioms component_fierz
#print axioms exchange_action
#print axioms exchange_symmetric
end LQG.Kinematics.Graph.SpinDiff
