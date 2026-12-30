import LQG.Geometry.ActualAL
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace LQG.Geometry.LegSubsetLift
noncomputable section
open Matrix Finset
open scoped Kronecker
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
variable {ι:Type} [Fintype ι] [DecidableEq ι]

abbrev Selected (s:Finset ι) := {i:ι // i∈s}
abbrev Other (s:Finset ι) := {i:ι // i∉s}
def selectedColor (n:ι→ℕ) (s:Finset ι) : Selected s→ℕ := fun i=>n i.val
def otherColor (n:ι→ℕ) (s:Finset ι) : Other s→ℕ := fun i=>n i.val

def selected (n:ι→ℕ) (s:Finset ι) (v:SpinBasis n) : SpinBasis (selectedColor n s) := fun i=>v i.val
def other (n:ι→ℕ) (s:Finset ι) (v:SpinBasis n) : SpinBasis (otherColor n s) := fun i=>v i.val

def join (n:ι→ℕ) (s:Finset ι) (p:SpinBasis (selectedColor n s)) (q:SpinBasis (otherColor n s)) : SpinBasis n := fun i=>if h:i∈s then p ⟨i,h⟩ else q ⟨i,h⟩

def split (n:ι→ℕ) (s:Finset ι) : SpinBasis n≃SpinBasis (selectedColor n s)×SpinBasis (otherColor n s) where
  toFun v:=(selected n s v,other n s v)
  invFun v:=join n s v.1 v.2
  left_inv v:=by funext i;by_cases h:i∈s <;> simp [join,selected,other,h]
  right_inv v:=by
    rcases v with ⟨p,q⟩
    apply Prod.ext
    · funext i;simp [selected,join,i.property]
    · funext i;simp [other,join,i.property]

def lift (n:ι→ℕ) (s:Finset ι) (A:Mat (SpinBasis (selectedColor n s))) : Mat (SpinBasis n) :=
    (A ⊗ₖ (1:Mat (SpinBasis (otherColor n s)))).submatrix (split n s) (split n s)

theorem lift_entry (n:ι→ℕ) (s:Finset ι) (A:Mat (SpinBasis (selectedColor n s))) (p q:SpinBasis n) :
    lift n s A p q=A (selected n s p) (selected n s q)*(1:Mat (SpinBasis (otherColor n s))) (other n s p) (other n s q) := rfl

theorem lift_mul (n:ι→ℕ) (s:Finset ι) (A B:Mat (SpinBasis (selectedColor n s))) : lift n s (A*B)=lift n s A*lift n s B := by
  unfold lift
  rw [submatrix_mul_equiv,←mul_kronecker_mul,one_mul]

theorem lift_one (n:ι→ℕ) (s:Finset ι) : lift n s 1=1 := by unfold lift;rw [one_kronecker_one,submatrix_one_equiv]

theorem lift_add (n:ι→ℕ) (s:Finset ι) (A B:Mat (SpinBasis (selectedColor n s))) : lift n s (A+B)=lift n s A+lift n s B := by ext p q;simp only [lift_entry,Matrix.add_apply,add_mul]

theorem lift_smul (n:ι→ℕ) (s:Finset ι) (z:ℂ) (A:Mat (SpinBasis (selectedColor n s))) : lift n s (z •A)=z •lift n s A := by ext p q;simp only [lift_entry,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem lift_star (n:ι→ℕ) (s:Finset ι) (A:Mat (SpinBasis (selectedColor n s))) : (lift n s A)ᴴ=lift n s Aᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply,lift_entry,star_mul']
  by_cases h:other n s p=other n s q <;> simp [Matrix.one_apply,h,eq_comm]

theorem lift_place (n:ι→ℕ) (s:Finset ι) (i:Selected s) (A:Matrix (dim n i.val) (dim n i.val) ℂ) : lift n s (place (dim (selectedColor n s)) i A)=place (dim n) i.val A := by
  ext p q
  simp only [lift_entry,place,Matrix.one_apply]
  by_cases h:∀k,k≠i.val→p k=q k
  · have hs:∀k:Selected s,k≠i→selected n s p k=selected n s q k := fun k hk=>h k.val (fun he=>hk (Subtype.ext he))
    have ho : other n s p=other n s q := by
      funext j
      exact h j.val (fun he=>j.property (he.symm ▸ i.property))
    rw [if_pos hs,if_pos ho,if_pos h,mul_one]
    rfl
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hki,hpq⟩:=h
    by_cases hk:k∈s
    · have hsub : ¬∀j:Selected s,j≠i→selected n s p j=selected n s q j := by intro hh;exact hpq (hh ⟨k,hk⟩ (fun he=>hki (congrArg Subtype.val he)))
      rw [if_neg hsub,zero_mul]
    · have hout : other n s p≠other n s q := by intro he;exact hpq (congrFun he ⟨k,hk⟩)
      rw [if_neg hout,mul_zero]

#print axioms split
#print axioms lift_mul
#print axioms lift_place
end
end LQG.Geometry.LegSubsetLift
