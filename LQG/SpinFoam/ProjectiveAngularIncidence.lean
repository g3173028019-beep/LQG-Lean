import LQG.SpinFoam.GramAngularLocalization

/-! Homogenized angular equations for a genuine anchored SL₂(C) saddle.
Each free frame compactifies separately as a nonzero projective 2×2
matrix; unlike SL₂(C) these can be singular. Both adapted coherent
directions are retained in every incidence. A single noncollinear
triangle obstructs a singular limit without any uniform stationary
phase or tail assumption. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix
open scoped Matrix
noncomputable section
def wedge(A B:Mat2)(k:Fin 2):ℂ:=A 0 k*B 1 k-A 1 k*B 0 k
def Aligned(A B:Mat2):Prop:=∀k,wedge A B k=0
def D(u v:ℂ):Mat2:=!![u,0;0,v]
theorem wedge_left(U A B:Mat2)(k:Fin 2):wedge (U*A) (U*B) k=U.det*wedge A B k:=by
  simp only [wedge,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two];ring
theorem apply_left(U:Mat2){A B:Mat2}(a:Aligned A B):Aligned (U*A) (U*B):=by
  intro k;rw [wedge_left,a,mul_zero]
theorem unit_cancel(U:Frame):U⁻¹.val*U.val=1 ∧ U.val*U⁻¹.val=1:=
  ⟨congrArg (fun a:Frame=>a.val) (inv_mul_cancel U),congrArg (fun a:Frame=>a.val) (mul_inv_cancel U)⟩
theorem aligned_anchor(U:Frame)(B:Mat2)(h:Aligned U.val B):∃u v:ℂ,B=U.val*D u v:=by
  let A:=U⁻¹.val*B
  have eq:=apply_left U⁻¹.val h;rw [(unit_cancel U).1] at eq
  have low:A 1 0=0:=by simpa [wedge,A] using eq 0
  have high:A 0 1=0:=by simpa [wedge,A] using eq 1
  have diag:A=D (A 0 0) (A 1 1):=by ext i j;fin_cases i <;>fin_cases j <;> simp [D,low,high]
  refine ⟨A 0 0,A 1 1,?_⟩;rw [←diag];change B=U.val*(U⁻¹.val*B)
  rw [←Matrix.mul_assoc,(unit_cancel U).2,one_mul]
theorem maybe_row(W Q P:Frame)(u v u' v':ℂ)
    (nW:∀i j,W.val i j≠0)(nP:∀i j,P.val i j≠0)
    (hu:u=0 ∨ v=0)(nz:¬(u=0 ∧ v=0))
    (h:Aligned (D u v*P.val) (W.val*D u' v'*Q.val)):u'=0 ∧ v'=0:=by
  let Z:=W.val*D u' v'
  have ret (i:Fin 2)(z:∀k,(Z*Q.val) i k=0)(k:Fin 2):Z i k=0:=by
    have eq:Z=(Z*Q.val)*Q⁻¹.val:=by rw [Matrix.mul_assoc,(unit_cancel Q).2,mul_one]
    calc Z i k=((Z*Q.val)*Q⁻¹.val) i k:=congrArg (fun m:Mat2=>m i k) eq
         _=0:=by simp [Matrix.mul_apply,z]
  rcases hu with a|b
  · subst u
    have nn:v≠0:=fun e=>nz ⟨rfl,e⟩
    have zero(k:Fin 2):(Z*Q.val) 0 k=0:=by
      have g:=h k;change (D 0 v*P.val) 0 k*(Z*Q.val) 1 k-(D 0 v*P.val) 1 k*(Z*Q.val) 0 k=0 at g
      have l:(D 0 v*P.val) 0 k=0:=by simp [D,Matrix.mul_apply,Fin.sum_univ_two]
      have r:(D 0 v*P.val) 1 k=v*P.val 1 k:=by simp [D,Matrix.mul_apply,Fin.sum_univ_two]
      simpa [l,r,nn,nP] using g
    have A:=ret 0 zero 0;have B:=ret 0 zero 1
    simpa [Z,D,Matrix.mul_apply,Fin.sum_univ_two,nW] using And.intro A B
  · subst v
    have nn:u≠0:=fun e=>nz ⟨e,rfl⟩
    have zero(k:Fin 2):(Z*Q.val) 1 k=0:=by
      have g:=h k;change (D u 0*P.val) 0 k*(Z*Q.val) 1 k-(D u 0*P.val) 1 k*(Z*Q.val) 0 k=0 at g
      have l:(D u 0*P.val) 0 k=u*P.val 0 k:=by simp [D,Matrix.mul_apply,Fin.sum_univ_two]
      have r:(D u 0*P.val) 1 k=0:=by simp [D,Matrix.mul_apply,Fin.sum_univ_two]
      simpa [l,r,nn,nP] using g
    have A:=ret 1 zero 0;have B:=ret 1 zero 1
    simpa [Z,D,Matrix.mul_apply,Fin.sum_univ_two,nW] using And.intro A B
#print axioms aligned_anchor
#print axioms maybe_row
end
end LQG.SpinFoam.AngularTriangle.Projective
