import LQG.SpinFoam.ReggeProjectiveMeasure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Exact (complex, not merely total-variation) change of chart for CP¹
and a pair of smooth bounded-support affine integration windows. The
Jacobian agrees with both end weights of a coherent face. -/
namespace LQG.SpinFoam.LightlikePort
open MeasureTheory Complex
noncomputable section
theorem integral_mob (g:SL2C)(F:ℂ→ℂ):
    (∫u,F u)=∫v, ((‖den g v‖^4)⁻¹:ℝ) • F (mob g v):=by
  have hs:= (isOpen_den_ne_zero g).measurableSet
  have hf:∀v∈{v|den g v≠0},HasFDerivWithinAt (mob g) ((1/den g v^2) • (1:ℂ→L[ℝ]ℂ)) {v|den g v≠0} v:=
    fun v h=>(hasDerivAt_mob g h).complexToReal_fderiv.hasFDerivWithinAt
  have hi:Set.InjOn (mob g) {v|den g v≠0}:=by intro u hu v hv e;rw [←mob_inv_mob g hu,←mob_inv_mob g hv,e]
  have cv:=integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi F
  rw [image_mob] at cv;simp only [abs_det_mob] at cv
  rwa [Measure.restrict_eq_self_of_ae_mem (s:={v|den g⁻¹ v≠0}) (ae_den_ne_zero g⁻¹),Measure.restrict_eq_self_of_ae_mem (s:={v|den g v≠0}) (ae_den_ne_zero g)] at cv
end
end LQG.SpinFoam.LightlikePort
namespace LQG.SpinFoam.GroupHessian
open MeasureTheory Complex LightlikePort Metric
open scoped ContDiff
noncomputable section
def poleSwap:Frame:=SL2C.mk 0 1 (-1) 0 (by norm_num)
def southern(v:ℂ):Spinor:=(v,-1)
theorem den_swap(v:ℂ):den poleSwap v=v:=by simp [den,poleSwap]
theorem mob_swap(v:ℂ):mob poleSwap v= -1/v:=by simp [mob,num,den,poleSwap]
theorem south_scale{v:ℂ}(nv:v≠0):southern v=scale v (chart (-1/v)):=by apply Prod.ext <;>simp [southern,scale,chart,nv,div_eq_mul_inv,mul_comm]
def cut:ContDiffBump (0:ℝ):=⟨1/3,2/3,by norm_num,by norm_num⟩
def northW(u:ℂ):ℝ:=cut (normSq u/(1+normSq u))
def southW(v:ℂ):ℝ:=1-cut (1/(1+normSq v))
theorem atlas_smooth:ContDiff ℝ ∞ northW ∧ ContDiff ℝ ∞ southW:=by
  have s:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have nz(u:ℂ):1+normSq u≠0:=(by linarith [normSq_nonneg u]:0<1+normSq u).ne'
  exact ⟨cut.contDiff.comp (s.div (contDiff_const.add s) nz),contDiff_const.sub (cut.contDiff.comp (contDiff_const.div (contDiff_const.add s) nz))⟩
theorem atlas_compact:tsupport northW⊆closedBall (0:ℂ) 2 ∧ tsupport southW⊆closedBall (0:ℂ) 2:=by
  have bound{u:ℂ}(hu:u∉closedBall (0:ℂ) 2):4<normSq u:=by
    rw [mem_closedBall,dist_zero_right,not_le] at hu;rw [normSq_eq_norm_sq];nlinarith
  constructor
  · apply (isClosed_closedBall).closure_subset_iff.mpr;intro u ne;by_contra no
    apply ne
    have p:0<1+normSq u:=by linarith [normSq_nonneg u]
    apply cut.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (normSq_nonneg u) p.le)]
    change 2/3≤normSq u/(1+normSq u);rw [le_div_iff₀ p];linarith [bound no]
  · apply (isClosed_closedBall).closure_subset_iff.mpr;intro u ne;by_contra no
    apply ne;change 1-cut (1/(1+normSq u))=0
    have p:0<1+normSq u:=by linarith [normSq_nonneg u]
    rw [cut.one_of_mem_closedBall,sub_self]
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    change 1/(1+normSq u)≤1/3;rw [div_le_iff₀ p];linarith [bound no]
theorem cover_windows{v:ℂ}(nz:v≠0):northW (-1/v)+southW v=1:=by
  have z:normSq v≠0:=fun h=>nz (normSq_eq_zero.mp h)
  have p:1+normSq v≠0:=(by linarith [normSq_nonneg v]:0<1+normSq v).ne'
  have e:normSq (-1/v)/(1+normSq (-1/v))=1/(1+normSq v):=by
    simp only [map_div₀,normSq_neg,map_one];field_simp [z,p] <;> ring_nf <;> field_simp [p] <;> ring
  unfold northW southW;rw [e];ring
theorem south_change(F:Spinor→ℂ)(hom:∀z {c:ℂ},c≠0→F (scale c z)=((‖c‖^4)⁻¹:ℝ) • F z):
    (∫u,(1-northW u) • F (chart u))=∫v,southW v • F (southern v):=by
  rw [integral_mob poleSwap];apply integral_congr_ae
  filter_upwards [ae_den_ne_zero poleSwap] with v nz
  rw [den_swap] at nz;rw [den_swap,mob_swap,south_scale nz,hom _ nz]
  have c:=cover_windows nz
  rw [show 1-northW (-1/v)=southW v by linarith,smul_comm]
#print axioms integral_mob
#print axioms south_change
#print axioms atlas_compact
end
end LQG.SpinFoam.GroupHessian
