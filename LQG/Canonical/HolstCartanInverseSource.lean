import Std
namespace LQG.Canonical.HolstCartanInverseSource
open Lean.Grind Std
variable {R:Type} [Field R]
abbrev I := Fin 4
def delta (i j:I):R := if i=j then 1 else 0
def sum4 (f:I→R):R := f 0+f 1+f 2+f 3
def B (t:I→I→I→R)(b:I):R := sum4 (fun j=>t j j b)
def wedge (t:I→I→I→R)(i j a b c:I):R := t i a b*delta j c+t i b c*delta j a+t i c a*delta j b
def Q (t:I→I→I→R)(i a b:I):R := sum4 (fun j=>wedge t i j j a b-wedge t j i j a b)
private theorem self (i:I):delta (R:=R) i i=1 := by simp [delta]
private theorem symd (i j:I):delta (R:=R) i j=delta j i := by unfold delta; grind
private theorem sift (f:I→R)(a:I):sum4 (fun j=>f j*delta j a)=f a := by
 have hh : ∀ a : I, a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide
 have h:=hh a
 rcases h with h|h|h|h <;> subst a <;> simp [sum4,delta] <;> grind
theorem contracted (t:I→I→I→R)(sk:∀i a b,t i a b= -(t i b a))(i a b:I):
 Q t i a b=t i a b+delta i a*B t b-delta i b*B t a := by
 have h1:=sift (fun j=>t i j a) b
 have h2:=sift (fun j=>t i b j) a
 have h3:=sift (fun j=>t j a b) i
 have d0:=symd (R:=R) i 0; have d1:=symd (R:=R) i 1
 have d2:=symd (R:=R) i 2; have d3:=symd (R:=R) i 3
 have s0:=sk 0 b 0; have s1:=sk 1 b 1; have s2:=sk 2 b 2; have s3:=sk 3 b 3; have s:=sk i b a
 simp only [sum4] at h1 h2 h3
 simp only [Q,sum4,wedge,self,B]
 grind
theorem trace4 (t:I→I→I→R)(sk:∀i a b,t i a b= -(t i b a))(b:I):
 sum4 (fun i=>Q t i i b)=4*B t b := by
 have h:=sift (fun i=>B t i) b
 simp only [sum4] at h ⊢
 rw [contracted t sk 0 0 b,contracted t sk 1 1 b,contracted t sk 2 2 b,contracted t sk 3 3 b]
 simp only [self]
 have z:t 0 0 b+t 1 1 b+t 2 2 b+t 3 3 b=B t b:=rfl
 grind
theorem recover (t:I→I→I→R)(sk:∀i a b,t i a b= -(t i b a))(i a b:I):
 4*t i a b=4*Q t i a b-delta i a*sum4 (fun j=>Q t j j b)+delta i b*sum4 (fun j=>Q t j j a) := by
 rw [contracted t sk i a b,trace4 t sk b,trace4 t sk a]; grind
#print axioms contracted
#print axioms trace4
#print axioms recover
end LQG.Canonical.HolstCartanInverseSource
