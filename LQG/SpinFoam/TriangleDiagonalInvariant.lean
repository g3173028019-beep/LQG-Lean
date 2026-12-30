import LQG.SpinFoam.CriticalGroupCoordinates
import Mathlib.Algebra.Polynomial.Roots

/-! Three true Lorentzian links already bound a node's rapidity: the two
anchored links and their common off-anchor face force a scalar quartic
in the SL₂(C) diagonal parameter (quadratic in its square). Corner
rotations come from the measured boundary spinors; the invariant is the
trace of the north rank-one projector against its conjugate. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix Laplace GroupHessian Polynomial
open scoped Matrix
noncomputable section
def diag(s:ℂˣ):Frame:=diagonal s s.ne_zero
theorem diag_mul(s t:ℂˣ):diag s*diag t=diag (s*t):=by
  apply Subtype.ext;simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j;fin_cases i <;>fin_cases j <;>simp [diag,Laplace.diagonal,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
theorem diag_one:diag 1=1:=by apply Subtype.ext;ext i j;fin_cases i <;>fin_cases j <;>simp [diag,Laplace.diagonal,LightlikePort.SL2C.mk]
theorem diag_inv(s:ℂˣ):(diag s)⁻¹=diag s⁻¹:=by
  apply inv_eq_of_mul_eq_one_right;rw [diag_mul,mul_inv_cancel,diag_one]
def trans(G:Frame):ℂ:=G.val 0 0*G.val 1 1
def northProjector:Mat2:=!![1,0;0,0]
theorem trace_interpretation(G:Frame):
    (northProjector*G.val*northProjector*G⁻¹.val).trace=trans G:=by
  change _=G.val 0 0*G.val 1 1
  change (northProjector*G.val*northProjector*G.val.adjugate).trace=_
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Matrix.mul_apply];simp [northProjector,Matrix.adjugate_fin_two]
theorem diagonal_invariant(s t:ℂˣ)(G:Frame):trans (diag s*G*diag t)=trans G:=by
  simp only [trans,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two];simp [diag,Laplace.diagonal];field_simp <;> ring
def plus(C B:Frame):ℂ:=C.val 0 0*C.val 1 0*B.val 0 0*B.val 0 1
def minus(C B:Frame):ℂ:=C.val 0 1*C.val 1 1*B.val 1 0*B.val 1 1
def middle(C B:Frame):ℂ:=C.val 0 0*C.val 1 1*B.val 0 0*B.val 1 1+C.val 0 1*C.val 1 0*B.val 0 1*B.val 1 0
theorem measured_corners(C B:Frame)(s:ℂˣ):
  trans (C*diag s*B)=plus C B*(s:ℂ)^2+middle C B+minus C B*((s:ℂ)^2)⁻¹:=by
  simp only [trans,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two];simp [diag,Laplace.diagonal,plus,middle,minus];field_simp <;> ring
def eqn(C B J:Frame)(w:ℂ):ℂ:=plus C B*w^4+(middle C B-trans J)*w^2+minus C B
theorem triangle_constraint(X Y A H B C D E:Frame)(s t v:ℂˣ)
    (a:X*B=A*diag s)(b:Y*D=H*diag t)(e:Y*E=X*C*diag v):
    eqn (H⁻¹*A) (B⁻¹*C) (D⁻¹*E) s=0:=by
  have comp: (H⁻¹*A)*diag s*(B⁻¹*C)=diag t*(D⁻¹*E)*diag v⁻¹:=by
    have x:X=A*diag s*B⁻¹:=by rw [←a];group
    have y:Y=H*diag t*D⁻¹:=by rw [←b];group
    have z:X*C=Y*E*(diag v)⁻¹:=by rw [e];group
    calc _=H⁻¹*(X*C):=by rw [x];group
         _= _:=by rw [z,y,←diag_inv];group
  have inv:=congrArg trans comp;rw [diagonal_invariant,measured_corners] at inv
  unfold eqn;field_simp at inv;linear_combination inv
def cornerPolynomial(C B J:Frame):ℂ[X]:=Polynomial.C (plus C B)*X^4+Polynomial.C (middle C B-trans J)*X^2+Polynomial.C (minus C B)
theorem evaluate(C B J:Frame)(w:ℂ):Polynomial.eval w (cornerPolynomial C B J)=eqn C B J w:=by simp [cornerPolynomial,eqn]
theorem nonzero(C B J:Frame)(hp:plus C B≠0):cornerPolynomial C B J≠0:=by
  intro h;have z:=congrArg (fun p:ℂ[X]=>p.coeff 4) h
  apply hp;simpa only [cornerPolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,if_pos,if_neg,show (2:ℕ)≠4 by decide,show (4:ℕ)≠2 by decide,show (0:ℕ)≠4 by decide,show (4:ℕ)≠0 by decide,mul_one,mul_zero,coeff_zero,add_zero,ite_false,ite_true] using z
theorem finite_choices(C B J:Frame)(hp:plus C B≠0):Set.Finite {z:ℂ|eqn C B J z=0}:=by
  have eq:{z:ℂ|eqn C B J z=0}=(cornerPolynomial C B J).rootSet ℂ:=by
    ext x;simp [Polynomial.mem_rootSet,evaluate,nonzero C B J hp,Polynomial.IsRoot]
  rw [eq];exact Polynomial.rootSet_finite ..
#print axioms triangle_constraint
#print axioms finite_choices
end
end LQG.SpinFoam.AngularTriangle
