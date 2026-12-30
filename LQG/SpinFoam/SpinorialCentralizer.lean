import LQG.SpinFoam.BenchmarkFrames
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Tracefree common spin-frame velocities are sl₂(C). Once one regular
wedge has shed its projective tangent its residual complex line is the
centralizer of the traceless relative Hermitian normal product. -/
namespace LQG.SpinFoam.GroupHessian
open Matrix Complex
noncomputable section

theorem tracefree_commuter (X B:Mat2)(x:X.trace=0)(b:B.trace=0)(p:B 0 1≠0)(h:X*B=B*X):
   ∃s:ℂ,X=s • B:=by
  let a:=X 0 1/B 0 1
  have e:a*(B 0 1)=X 0 1:=div_mul_cancel₀ _ p
  have h0:=congrFun (congrFun h 0) 0
  have h1:=congrFun (congrFun h 0) 1
  rw [trace_fin_two] at x b
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h0 h1
  have k0:X 0 0*(B 0 1)=X 0 1*B 0 0:=by linear_combination h1/2+(B 0 1/2)*x-(X 0 1/2)*b
  have k1:X 1 0*B 0 1=X 0 1*B 1 0:=by linear_combination -h0
  have c0:X 0 0=a*B 0 0:=(mul_right_cancel₀ p (by linear_combination k0-(B 0 0)*e))
  have c1:X 1 0=a*B 1 0:=(mul_right_cancel₀ p (by linear_combination k1-(B 1 0)*e))
  refine ⟨a,?_⟩;ext i j;fin_cases i <;> fin_cases j
  · exact c0
  · exact e.symm
  · exact c1
  · change X 1 1=a*B 1 1;linear_combination x-a*b-c0

def threeAxes (P Q R:Mat2):Matrix (Fin 3) (Fin 3) ℂ:=!![
      P 0 0,Q 0 0,R 0 0;
      P 0 1,Q 0 1,R 0 1;
      P 1 0,Q 1 0,R 1 0]

theorem three_rigid(P Q R:Mat2)(d:(threeAxes P Q R).det≠0)(s t u:ℂ)(H:s • P-t • Q=u • R):s=0 ∧ t=0:=by
  have e(i j:Fin 2):P i j*s + Q i j*(-t)+R i j*(-u)=0:=by
    have v:=congrFun (congrFun H i) j
    change s*P i j - t*Q i j=u*R i j at v;linear_combination v
  have v:(threeAxes P Q R)*ᵥ ![s,-t,-u]=0:=by
    funext i;fin_cases i
    · simpa [threeAxes,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using e 0 0
    · simpa [threeAxes,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using e 0 1
    · simpa [threeAxes,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using e 1 0
  have N:(![s,-t,-u]:Fin 3→ℂ)=0:=(threeAxes P Q R).mulVec_injective_of_det_ne_zero d (v.trans (Matrix.mulVec_zero _).symm)
  exact ⟨by simpa using congrFun N 0,by simpa using congrFun N 1⟩

#print axioms tracefree_commuter
#print axioms three_rigid
end
end LQG.SpinFoam.GroupHessian
