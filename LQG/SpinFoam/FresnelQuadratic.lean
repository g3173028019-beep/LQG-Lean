import LQG.SpinFoam.FresnelSchurStep
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-! Real form of a complex symmetric n-variable Fresnel integral:
absolute convergence under a strictly positive regulator and actual
one-variable Gaussian integration for a single Schur pivot. -/
namespace LQG.SpinFoam.Fresnel
open Complex Matrix Finset MeasureTheory
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
variable {n:ℕ}
def quad(A:Sq n)(y:Fin n→ℂ):ℂ:=∑i,y i*(A *ᵥ y) i
def rvec(x:Fin n→ℝ):Fin n→ℂ:=fun i=>(x i:ℂ)
def gauss(A:Sq n)(x:Fin n→ℝ):ℂ:=Complex.exp (-quad A (rvec x))
def gaussian(A:Sq n):ℂ:=∫x,gauss A x

theorem real_quad(A:Sq n)(x:Fin n→ℝ):quad A (rvec x)=tested A (rvec x):=by
  simp [quad,tested,rvec]
theorem real_mass(x:Fin n→ℝ):mass (rvec x)=∑i,x i^2:=by simp [mass,rvec,Complex.normSq_ofReal,pow_two]
theorem gauss_bound{δ:ℝ}{A:Sq n}(h:coercive δ A)(x:Fin n→ℝ):
    ‖gauss A x‖≤∏i,Real.exp (-δ*(x i)^2):=by
  rw [gauss,norm_exp,neg_re,←Real.exp_sum,←mul_sum,real_quad]
  exact Real.exp_le_exp.mpr (by have k:=h (rvec x);rw [real_mass] at k;linarith)
theorem gauss_integrable{δ:ℝ}(d:0<δ){A:Sq n}(h:coercive δ A):Integrable (gauss A):=by
  have b:Integrable (fun x:Fin n→ℝ=>∏i,Real.exp (-δ*(x i)^2)):=
    Integrable.fintype_prod (ι:=Fin n) (μ:=fun _=>(volume:Measure ℝ)) (f:=fun _ (r:ℝ)=>Real.exp (-δ*r^2)) (fun _=>integrable_exp_neg_mul_sq d)
  apply b.mono' _ (ae_of_all _ (gauss_bound h))
  have c:Continuous (gauss A):=by unfold gauss quad rvec mulVec dotProduct;fun_prop
  exact c.aestronglyMeasurable

theorem cross_symm(A:Sq (n+1))(s:symmetric A)(y:Fin n→ℂ):
    (∑ i,y i*A i.succ 0)=crossRow A y:=by
  apply sum_congr rfl;intro i _;rw [s i.succ 0,mul_comm]
theorem quad_cons(A:Sq (n+1))(s:symmetric A)(t:ℂ)(y:Fin n→ℂ):
    quad A (Fin.cons t y)=A 0 0*t^2+2*t*crossRow A y+quad (tile A) y:=by
  rw [quad,Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ,whole_first,whole_tail,mul_add,sum_add_distrib,←mul_assoc,←sum_mul,cross_symm A s]
  unfold quad;ring
theorem quad_reduced(A:Sq (n+1))(s:symmetric A)(y:Fin n→ℂ):
    quad (reduced A) y=quad (tile A) y-(A 0 0)⁻¹*(crossRow A y)^2:=by
  simp only [quad,tail_mul,mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul,cross_symm A s];ring
theorem rvec_cons(t:ℝ)(y:Fin n→ℝ):rvec (Fin.cons t y)=Fin.cons (t:ℂ) (rvec y):=by
  funext i;refine Fin.cases ?_ (fun j=>?_) i <;>simp [rvec]
theorem integrate_pivot{δ:ℝ}(d:0<δ)(A:Sq (n+1))(s:symmetric A)(h:coercive δ A)(y:Fin n→ℝ):
    (∫t:ℝ,gauss A (Fin.cons t y))=(↑Real.pi/A 0 0)^(1/2:ℂ)*gauss (reduced A) y:=by
  have p:=d.trans_le (pivot_real h 0);have ne:A 0 0≠0:=by intro e;rw [e,zero_re] at p;exact lt_irrefl _ p
  have j:=integral_cexp_quadratic (b:= -A 0 0) (by simpa using p) (-2*crossRow A (rvec y)) (-quad (tile A) (rvec y))
  simp only [neg_neg] at j
  calc
    _=∫t:ℝ,Complex.exp ((-A 0 0)*(t:ℂ)^2+(-2*crossRow A (rvec y))*(t:ℂ)+(-quad (tile A) (rvec y))):=by
      apply integral_congr_ae;apply ae_of_all;intro t;dsimp only;unfold gauss;rw [rvec_cons,quad_cons A s];congr 1;ring
    _=_:=by rw [j];congr 1;unfold gauss;rw [quad_reduced A s];congr 1;field_simp [ne];ring

#print axioms gauss_integrable
#print axioms integrate_pivot
end
end LQG.SpinFoam.Fresnel
