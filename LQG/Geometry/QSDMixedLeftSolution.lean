namespace LQG.Geometry.QSDMixedLeftSolution
variable {S U V : Type}
def joint (x : U) (z : V) (eu : U → S) (kin : V → S) (eu1 : V → S) (zero : S) : Prop :=
 eu x = kin z ∧ eu1 z = zero
theorem construct (eu : U → S) (kin eu1 : V → S) (one : S → U) (two : S → V)
 (zero : S) (h₁ : ∀ y, eu (one y) = y) (h₂ : ∀ y, kin (two y)=y)
 (h₃ : ∀ y, eu1 (two y)=zero) (y : S) (hy : y ≠ zero) :
 joint (one y) (two y) eu kin eu1 zero ∧ eu (one y) ≠ zero ∧ kin (two y) ≠ zero := by
 exact ⟨⟨(h₁ y).trans (h₂ y).symm,h₃ y⟩,fun h => hy ((h₁ y).symm.trans h),fun h => hy ((h₂ y).symm.trans h)⟩
theorem independent (kin : V → S) (two : S → V)
 (h₂ : ∀ y,kin (two y)=y) {y z : S} (h : two y=two z) : y=z :=
 (h₂ y).symm.trans ((congrArg kin h).trans (h₂ z))
#print axioms construct
end LQG.Geometry.QSDMixedLeftSolution
