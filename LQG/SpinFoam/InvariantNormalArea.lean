import LQG.SpinFoam.GeometricVelocityRigidity
import LQG.SpinFoam.CommonGroupVelocity

/-! Convert between actual SL₂(C) node frames, their unit future normals
and a Lorentz-invariant triangle-area measure. The squared transverse
area is the Gram determinant of three future unit time axes; thus the
geometric rank condition can be tested using rapidities only. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Benchmark
open scoped Matrix ComplexConjugate
noncomputable section

def readNormal(H:Mat2):Four:=
 (((H 0 0).re+(H 1 1).re)/2,(H 0 1).re,-(H 0 1).im,((H 0 0).re-(H 1 1).re)/2)
theorem normal_recovered(H:Mat2)(herm:Hᴴ=H):hermitianFour (readNormal H)=H:=by
  have h(i j:Fin 2):conj (H j i)=H i j:=congrArg (fun A:Mat2=>A i j) herm
  have a:=congrArg Complex.im (h 0 0);have b:=congrArg Complex.im (h 1 1)
  have c:=congrArg Complex.re (h 1 0);have d:=congrArg Complex.im (h 1 0)
  simp only [conj_im,conj_re] at a b c d
  ext i j;fin_cases i <;>fin_cases j <;>apply Complex.ext <;>simp [hermitianFour,readNormal,Complex.mul_im,Complex.mul_re] <;>linarith

def normalAt(X:Frame):Four:=readNormal (boostGram X)
theorem normal_at_recovers(X:Frame):hermitianFour (normalAt X)=boostGram X:=normal_recovered _ (by simp [boostGram])
theorem normal_at_unit(X:Frame):mink (normalAt X) (normalAt X)= -1:=by
  have h:=hermitianFour_det (normalAt X);rw [normal_at_recovers,boostGram_det] at h
  have e:=congrArg Complex.re h;simp only [one_re,ofReal_re] at e;linarith
def coshBetween(X Y:Frame):ℝ:=(boostGram (X⁻¹*Y)).trace.re/2
theorem cosh_is_gram(X Y:Frame):coshBetween X Y= -mink (normalAt X) (normalAt Y):=by
  unfold coshBetween;rw [relative_trace_from_normals,←normal_at_recovers X,←normal_at_recovers Y,normal_trace_pair,ofReal_re];ring
theorem cosh_is_time(X:Frame):coshBetween 1 X=(normalAt X).1:=by simp [coshBetween,normalAt,readNormal,trace_fin_two]
theorem gauge_cosh(W X Y:Frame):coshBetween (W*X) (W*Y)=coshBetween X Y:=by
  unfold coshBetween;rw [show (W*X)⁻¹*(W*Y)=X⁻¹*Y by group]
def triangleGram(a b c:ℝ):ℝ:=1 + 2*a*b*c-a^2-b^2-c^2
theorem spatial_triangle(N M:Four)(n:mink N N= -1)(m:mink M M= -1):
    areaSq N.2 M.2=triangleGram N.1 M.1 (-mink N M):=by
  have n1:eu N.2 N.2=N.1^2-1:=by unfold mink at n;linarith
  have m1:eu M.2 M.2=M.1^2-1:=by unfold mink at m;linarith
  rw [areaSq,n1,m1];unfold triangleGram mink;ring
theorem covariant_area(A X Y:Frame):
  areaSq (normalAt (A⁻¹*X)).2 (normalAt (A⁻¹*Y)).2=
  triangleGram (coshBetween A X) (coshBetween A Y) (coshBetween X Y):=by
  rw [spatial_triangle _ _ (normal_at_unit _) (normal_at_unit _),←cosh_is_gram,←cosh_is_time,←cosh_is_time,gauge_cosh]
  have k(T:Frame):coshBetween 1 (A⁻¹*T)=coshBetween A T:=by
    rw [←gauge_cosh A];simp
  rw [k,k]

#print axioms normal_at_unit
#print axioms covariant_area
end
end LQG.SpinFoam.GroupHessian
