import LQG.SpinFoam.GroupSpinorChart
import LQG.SpinFoam.PortBruhatHaar

/-! Genuine Bruhat ↔ local triangular-exponential SL₂(C) coordinate
change. For q=(raising,lowering,diagonal) its complex determinant is
−exp(−3q₂). Dividing by the physical Bruhat |d|² factor leaves strictly
positive volume density exp(−4 Re q₂) at each gauge-free group node. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset MeasureTheory LightlikePort Set
open scoped BigOperators Matrix Topology
noncomputable section
abbrev C3:=Fin 3→ℂ
def diagExp(q:C3):ℂ:=Complex.exp (-q 2)
def brCoords(q:C3):C3:=![q 0*diagExp q,q 1*diagExp q,diagExp q]
def toJet(q:C3):Jet:=⟨q 2,q 0,q 1⟩
theorem triangular_bruhat(q:C3):(bruhat (brCoords q)).val=raw 1 (toJet q) 1:=by
  have p:brCoords q 2≠0:=Complex.exp_ne_zero _
  have dia:Complex.exp (q 2)*diagExp q=1:=by rw [diagExp,←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [bruhat_apply p];ext i j;fin_cases i <;>fin_cases j <;>simp [brCoords,raw,toJet,h,hi,diagExp]
  · dsimp [diagExp] at dia;field_simp [Complex.exp_ne_zero];linear_combination -dia
  · ring
def brJac(q:C3):Matrix (Fin 3) (Fin 3) ℂ:=
  !![diagExp q,0,-(q 0*diagExp q);0,diagExp q,-(q 1*diagExp q);0,0,-diagExp q]
def brD(q:C3):C3→L[ℂ] C3:=ContinuousLinearMap.pi (fun i=>∑j,brJac q i j • ContinuousLinearMap.proj j)
theorem br_complex_det(q:C3):(brJac q).det= -(diagExp q)^3:=by rw [Matrix.det_fin_three];simp [brJac];ring
theorem br_derivative(q:C3):HasFDerivAt brCoords (brD q) q:=by
  have P(j:Fin 3):HasFDerivAt (fun x:C3=>x j) (ContinuousLinearMap.proj (R:=ℂ) j) q:=hasFDerivAt_apply _ _
  have E:HasFDerivAt diagExp (diagExp q • -(ContinuousLinearMap.proj (R:=ℂ) 2)) q:=(P 2).neg.cexp
  rw [hasFDerivAt_pi'];intro i;simp only [brD,ContinuousLinearMap.proj_pi]
  fin_cases i
  · apply ((P 0).mul E).congr_fderiv;ext v;simp [brJac,Fin.sum_univ_three];ring
  · apply ((P 1).mul E).congr_fderiv;ext v;simp [brJac,Fin.sum_univ_three];ring
  · apply E.congr_fderiv;ext v;simp [brJac,Fin.sum_univ_three]
theorem real_jacobian(q:C3):|((brD q).restrictScalars ℝ).det|=‖diagExp q‖^6:=by
  have L:((brD q):C3→ₗ[ℂ]C3)=Matrix.toLin' (brJac q):=by apply LinearMap.ext;intro v;funext i;simp [brD,Matrix.toLin'_apply,mulVec,dotProduct]
  have J:((brD q).restrictScalars ℝ).det=Algebra.norm ℝ (LinearMap.det ((brD q):C3→ₗ[ℂ]C3)):=LinearMap.det_restrictScalars
  rw [J,L,LinearMap.det_toLin',br_complex_det,Algebra.norm_complex_apply,normSq_eq_norm_sq,norm_neg,norm_pow,abs_of_nonneg (by positivity)];ring
def chartStrip:Set C3:={q | -Real.pi<(q 2).im ∧ (q 2).im<Real.pi}
theorem chart_strip_open:IsOpen chartStrip:=by
  unfold chartStrip;exact (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 2))).inter (isOpen_lt (Complex.continuous_im.comp (continuous_apply 2)) continuous_const)
theorem chart_injective:InjOn brCoords chartStrip:=by
  intro q h y k eq
  have p(x:C3)(hx:x∈chartStrip):Complex.log (diagExp x)= -(x 2):=by apply Complex.log_exp <;>rw [Complex.neg_im] <;> linarith [hx.1,hx.2]
  have Q:diagExp q=diagExp y:=congrFun eq 2
  have two:q 2=y 2:=by have d:=congrArg Complex.log Q;rw [p q h,p y k,neg_inj] at d;exact d
  funext i;fin_cases i
  · have d:q 0*diagExp q=y 0*diagExp y:=congrFun eq 0
    rw [Q] at d;exact mul_right_cancel₀ (Complex.exp_ne_zero _) d
  · have d:q 1*diagExp q=y 1*diagExp y:=congrFun eq 1
    rw [Q] at d;exact mul_right_cancel₀ (Complex.exp_ne_zero _) d
  · exact two
theorem density_ratio(q:C3):|((brD q).restrictScalars ℝ).det| * (‖brCoords q 2‖^2)⁻¹=Real.exp (-4*(q 2).re):=by
  rw [real_jacobian];change ‖diagExp q‖^6*(‖diagExp q‖^2)⁻¹=_
  have pos:‖diagExp q‖≠0:=norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  calc _=‖diagExp q‖^4:=by field_simp
       _=Real.exp (-4*(q 2).re):=by rw [diagExp,norm_exp,neg_re,←Real.exp_nat_mul];congr 1;norm_num
#print axioms br_derivative
#print axioms density_ratio
end
end LQG.SpinFoam.GroupHessian
