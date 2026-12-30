import LQG.Continuum.FluxCentralizer
/-! Central commutation signs for exact projectively flat SU(2) cycle
holonomies. All group words are actual matrix products, not assumed
generators of a Clifford algebra. -/
noncomputable section
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube LQG.Continuum.MatrixClass
abbrev F:=ZMod 2
theorem binary (a:F):a=0∨a=1:=by decide +revert
def phase (a:F):SU2:=if a=0 then 1 else Lightlike.SU2.negOne
@[simp] theorem phase_zero:phase 0=1:=by simp [phase]
@[simp] theorem phase_one:phase 1=Lightlike.SU2.negOne:=by simp [phase]
theorem phase_add (a b:F):phase (a+b)=phase a*phase b:=by
  have hs:Lightlike.SU2.negOne*Lightlike.SU2.negOne=1:=by simpa [pow_two] using neg_square
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> simp [CharTwo.add_self_eq_zero,hs]
theorem phase_comm (a:F) (g:SU2):phase a*g=g*phase a:=by
  rcases binary a with rfl|rfl
  · simp [phase]
  · simpa [phase] using ((mul_inv_eq_iff_eq_mul.mp (neg_central g)).symm)
theorem phase_injective:Function.Injective phase:=by
  have ne:(1:SU2)≠Lightlike.SU2.negOne:=by
    intro he;have hv:=congrArg (fun g:SU2=>g.val 0 0) he
    norm_num [Lightlike.SU2.negOne_coe] at hv
  intro a b h;rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> simp_all [phase,ne.symm]

def Rel (a:F) (A B:SU2):Prop:=A*B=phase a*(B*A)
@[simp] theorem rel_zero {A B:SU2}:Rel 0 A B ↔ A*B=B*A:=by simp [Rel]
theorem Rel.unique {a b:F} {A B:SU2} (h:Rel a A B) (k:Rel b A B):a=b:=
  phase_injective (mul_right_cancel (h.symm.trans k))
theorem Rel.swap {a:F} {A B:SU2} (h:Rel a A B):Rel a B A:=by
  unfold Rel at *;rw [h,←mul_assoc,←phase_add,CharTwo.add_self_eq_zero,phase_zero,one_mul]
theorem Rel.right {a b:F} {A B C:SU2} (h:Rel a A B) (k:Rel b A C):Rel (a+b) A (B*C):=by
  unfold Rel at *
  have move:B*(phase b*(C*A))=phase b*(B*(C*A)):=by
    rw [←mul_assoc,←phase_comm,mul_assoc]
  calc A*(B*C)=(A*B)*C:=(mul_assoc _ _ _).symm
       _=phase a*(B*(A*C)):=by rw [h];simp only [mul_assoc]
       _=phase a*(phase b*(B*(C*A))):=by rw [k,move]
       _=phase (a+b)*((B*C)*A):=by rw [phase_add];simp only [mul_assoc]
theorem Rel.left {a b:F} {A B C:SU2} (h:Rel a A C) (k:Rel b B C):Rel (a+b) (A*B) C:=
  (h.swap.right k.swap).swap
def pick (a:F) (g:SU2):SU2:=if a=0 then 1 else g
theorem Rel.pickRight {a:F} {A B:SU2} (h:Rel a A B) (p:F):Rel (p*a) A (pick p B):=by
  rcases binary p with rfl|rfl
  · simp [pick,Rel]
  · simpa [pick] using h
theorem Rel.pickLeft {a:F} {A B:SU2} (h:Rel a A B) (p:F):Rel (p*a) (pick p A) B:=
  (h.swap.pickRight p).swap
#print axioms phase_injective
#print axioms Rel.right
end LQG.Continuum.Sheet.Twist
