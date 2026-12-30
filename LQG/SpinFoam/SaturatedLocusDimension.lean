import LQG.SpinFoam.SaturatedFrameVariety
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Every realized real-saturated Lorentzian boundary gives at least two
complex algebraic parameters of unrestricted modulus saturation, even
though its full complex stationary orbit can be isolated. Use the
actual 16 coordinate specializations and the 14 verified physical
equations, not a count of constraints assumed independent. -/
namespace LQG.SpinFoam.SaturatedFrameVariety
open Complex MvPolynomial Set Finset Ideal
noncomputable section
def specialize(u:V→ℂ)(s:Finset V):P→+*P:=eval₂Hom C (fun i=>if i∈s then C (u i) else X i)
@[simp] theorem spec_const(u:V→ℂ)(s:Finset V)(c:ℂ):specialize u s (C c)=C c:=by simp [specialize]
@[simp] theorem spec_var(u:V→ℂ)(s:Finset V)(i:V):specialize u s (X i)=if i∈s then C (u i) else X i:=by simp [specialize]
def specIdeal(u:V→ℂ)(s:Finset V):Ideal P:=RingHom.ker (specialize u s)
instance ideal_prime(u:V→ℂ)(s:Finset V):(specIdeal u s).IsPrime:=RingHom.ker_isPrime _
theorem compose_specs(u:V→ℂ){s t:Finset V}(hs:s⊆t):(specialize u t).comp (specialize u s)=specialize u t:=by
  apply MvPolynomial.ringHom_ext
  · intro c;simp
  · intro i;by_cases h:i∈s
    · simp [h,hs h]
    · simp [h]
theorem spec_mono(u:V→ℂ){s t:Finset V}(hs:s⊆t):specIdeal u s≤ specIdeal u t:=by
  intro p hp;change specialize u s p=0 at hp;change specialize u t p=0
  rw [←compose_specs u hs,RingHom.comp_apply,hp,map_zero]
theorem proper_step(u:V→ℂ){s:Finset V}{i:V}(hi:i∉s):specIdeal u s< specIdeal u (insert i s):=by
  refine lt_of_le_of_ne (spec_mono u (Finset.subset_insert i s)) ?_
  intro same
  let w:P:=X i-C (u i)
  have hw:w∈specIdeal u (insert i s):=by change specialize u _ w=0;simp [w]
  rw [←same] at hw;change specialize u s w=0 at hw
  have z:(X i:P)=C (u i):=by simpa [w,hi,sub_eq_zero] using hw
  have bad:=congrArg (eval (fun j=>u j+1)) z
  simpa using bad
theorem height_coordinates(u:V→ℂ)(s:Finset V):(s.card:ℕ∞)≤(specIdeal u s).height:=by
  induction s using Finset.induction with
  | empty=>simp
  | @insert i s hi ih=>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    calc (s.card:ℕ∞)+1 ≤ (specIdeal u s).height+1 := by gcongr
         _ ≤ _ := height_add_one_le_of_lt_of_isPrime (proper_step u hi)
theorem spec_all(u:V→ℂ):specialize u univ=C.comp (eval u):=by ext <;>simp
def constraints(ξ η:B):Set P:=Set.range (eqn ξ η)
def presentation(ξ η:B):Ideal P:=Ideal.span (constraints ξ η)
theorem constraint_count(ξ η:B):(constraints ξ η).encard≤14:=by
  have t:=Set.encard_image_le (eqn ξ η) Set.univ
  rw [Set.image_univ,Set.encard_univ,ENat.card_eq_coe_fintype_card,shape_count.2] at t;exact t
theorem dimension_at_root(ξ η:B)(u:V→ℂ)(root:∀j,eval u (eqn ξ η j)=0):
    2≤ringKrullDim (P ⧸ presentation ξ η):=by
  let J:=specIdeal u univ
  have sub:constraints ξ η⊆J:=by
    rintro _ ⟨j,rfl⟩
    change specialize u univ (eqn ξ η j)=0;rw [spec_all,RingHom.comp_apply,root j,map_zero]
  have big:(16:ℕ∞)≤J.height:=by
    have h:=height_coordinates u univ;rw [Finset.card_univ,shape_count.1] at h;exact_mod_cast h
  have small:=Ideal.height_le_ringKrullDim_quotient_add_encard (p:=J) (constraints ξ η) sub
  have right:(16:WithBot ℕ∞)≤ringKrullDim (P ⧸ presentation ξ η)+14:=by
    calc (16:WithBot ℕ∞)≤(J.height:WithBot ℕ∞):=by
           have h:=WithBot.coe_le_coe.mpr big
           norm_num at h ⊢;exact h
         _ ≤ ringKrullDim (P ⧸ presentation ξ η)+↑((constraints ξ η).encard) := small
         _ ≤ _ := by
           have h:=WithBot.coe_le_coe.mpr (constraint_count ξ η)
           norm_num at h;gcongr
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c:=14)).mp
  exact right
theorem nonempty_physical_dimension(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1)(T:Tet→Frame)(anchor:T 0=1)(sat:saturated T ξ η):
    2≤ringKrullDim (P ⧸ presentation ξ η):=dimension_at_root ξ η _ ((physical_iff T anchor ξ η ux uy).mp sat)
#print axioms dimension_at_root
#print axioms nonempty_physical_dimension
end
end LQG.SpinFoam.SaturatedFrameVariety
