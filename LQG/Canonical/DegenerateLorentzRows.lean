import Std
namespace LQG.Canonical.DegenerateLorentzRows
abbrev Mat := Fin 4→Fin 4→Int
def eps (i j k:Nat):Int :=
 if (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) then 1
 else if (i=0 ∧ j=2 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) ∨ (i=1 ∧ j=0 ∧ k=2) then -1 else 0
def rot (i:Fin 3):Mat := fun a b=>if a=0 ∨ b=0 then 0 else eps (a.val-1) i.val (b.val-1)
def boost (i:Fin 3):Mat := fun a b=>if (a=0 ∧ b.val=i.val+1) ∨ (b=0 ∧ a.val=i.val+1) then 1 else 0
def prod (A B:Mat)(a b:Fin 4):Int:=A a 0*B 0 b+A a 1*B 1 b+A a 2*B 2 b+A a 3*B 3 b
def comm (A B:Mat)(a b:Fin 4):Int:=prod A B a b-prod B A a b
def crossGen (G:Fin 3→Mat)(i j:Fin 3)(a b:Fin 4):Int:=eps i.val j.val 0*G 0 a b+eps i.val j.val 1*G 1 a b+eps i.val j.val 2*G 2 a b
theorem lorentz : ∀(i j:Fin 3)(a b:Fin 4),
 comm (rot i) (rot j) a b=crossGen rot i j a b ∧
 comm (boost i) (boost j) a b= -(crossGen rot i j a b) ∧
 comm (rot i) (boost j) a b=crossGen boost i j a b := by decide +kernel
#print axioms lorentz
end LQG.Canonical.DegenerateLorentzRows
