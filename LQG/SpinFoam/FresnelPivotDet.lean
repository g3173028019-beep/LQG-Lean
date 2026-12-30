import LQG.SpinFoam.FresnelSchurStep

/-! Determinant update for integration in one real coordinate. The
pivot is a scalar, and block elementary elimination never reorders the
original coordinates with different row/column orientation. -/
namespace LQG.SpinFoam.Fresnel
open Matrix
open scoped Matrix
noncomputable section
variable {n:ℕ}
def splitPivot (n:ℕ):Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun:=Sum.elim (fun _=>0) Fin.succ
  invFun:=Fin.cases (.inl ()) (.inr ·)
  left_inv:=by intro x;cases x with | inl i=>cases i;rfl | inr i=>simp
  right_inv:=by intro i;refine Fin.cases ?_ (fun j=>?_ ) i <;> simp
theorem pivot_det(A:Sq (n+1))(ha:A 0 0≠0):A.det=A 0 0*(reduced A).det:=by
  let aa:Matrix Unit Unit ℂ:=fun _ _=>A 0 0
  let b:Matrix Unit (Fin n) ℂ:=fun _ j=>A 0 j.succ
  let c:Matrix (Fin n) Unit ℂ:=fun i _=>A i.succ 0*(A 0 0)⁻¹
  have fac:A.submatrix (splitPivot n) (splitPivot n)=
      fromBlocks (1:Matrix Unit Unit ℂ) 0 c (1:Sq n)*fromBlocks aa b 0 (reduced A):=by
    rw [fromBlocks_multiply];simp only [Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
    ext (u|i) (v|j)
    · rfl
    · rfl
    · change A i.succ 0=(c*aa) i v
      rw [Matrix.mul_apply];simp [c,aa,mul_assoc,ha]
    · change A i.succ j.succ=(c*b) i j+reduced A i j
      rw [Matrix.mul_apply];simp [c,b,reduced]
  rw [←det_submatrix_equiv_self (splitPivot n) A,fac,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,det_unique]
  simp [aa]
#print axioms pivot_det
end
end LQG.SpinFoam.Fresnel
