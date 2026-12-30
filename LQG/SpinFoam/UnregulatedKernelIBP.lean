import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! A compact nonstationary patch of a true complex spin-foam kernel K.
No true logarithm or branch at zeros is needed: ∂K^{m+1}=(m+1)K^m∂K.
A/∂K is smooth across possible exterior zeros since A vanishes locally
there. This identity uses actual Lebesgue integration, no Abel window. -/
namespace LQG.SpinFoam.KernelIBP
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
def dir(f:E→ℂ)(v:E)(x:E):ℂ:=fderiv ℝ f x v
theorem dir_smooth {f:E→ℂ}(sm:ContDiff ℝ ∞ f)(v:E):ContDiff ℝ ∞ (dir f v):=(sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
def primitive(f A:E→ℂ)(v:E)(x:E):ℂ:=A x/dir f v x
def transfer(f A:E→ℂ)(v:E):E→ℂ:=dir (primitive f A v) v
theorem prim_support(f A:E→ℂ)(v:E):tsupport (primitive f A v)⊆tsupport A:=by
  apply closure_mono;intro x hx;apply mem_support.mpr;intro z;apply hx;change A x/dir f v x=0;rw [z,zero_div]
theorem prim_smooth{f A:E→ℂ}{v:E}(s:ContDiff ℝ ∞ f)(a:ContDiff ℝ ∞ A)(ok:∀x∈tsupport A,dir f v x≠0):ContDiff ℝ ∞ (primitive f A v):=by
  rw [contDiff_iff_contDiffAt];intro x
  by_cases k:x∈tsupport A
  · change ContDiffAt ℝ ∞ (fun y=>A y/dir f v y) x
    simp only [div_eq_mul_inv]
    exact a.contDiffAt.mul ((contDiffAt_inv (𝕜:=ℝ) (ok x k)).comp x (dir_smooth s v).contDiffAt)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp k] with y hy
    change A y / _ = 0;rw [hy,Pi.zero_apply,zero_div]
theorem transferred{f A:E→ℂ}{v:E}(s:ContDiff ℝ ∞ f)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀x∈tsupport A,dir f v x≠0):
    ContDiff ℝ ∞ (transfer f A v) ∧ HasCompactSupport (transfer f A v) ∧ tsupport (transfer f A v)⊆tsupport A:=by
  let p:=primitive f A v
  have pc:HasCompactSupport p:=ac.of_isClosed_subset (isClosed_tsupport _) (prim_support f A v)
  exact ⟨dir_smooth (prim_smooth s a ok) v,pc.fderiv_apply ℝ v,(tsupport_fderiv_apply_subset ℝ v).trans (prim_support f A v)⟩
def moment(f A:E→ℂ)(m:ℕ):ℂ:=∫x,f x^m*A x ∂μ
theorem kernel_ibp{f A:E→ℂ}{v:E}(s:ContDiff ℝ ∞ f)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀x∈tsupport A,dir f v x≠0)(m:ℕ):
    ((m+1:ℕ):ℂ)*moment μ f A m= -moment μ f (transfer f A v) (m+1):=by
  let P:=primitive f A v;let g:=fun x=>f x^(m+1)
  have ps:ContDiff ℝ ∞ P:=prim_smooth s a ok
  have gs:ContDiff ℝ ∞ g:=s.pow _
  have pc:HasCompactSupport P:=ac.of_isClosed_subset (isClosed_tsupport _) (prim_support f A v)
  have pd:=dir_smooth ps v;have gd:=dir_smooth gs v
  have hIBP:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (v:=v) (f:=P) (g:=g)
    ((pd.continuous.mul gs.continuous).integrable_of_hasCompactSupport ((pc.fderiv_apply ℝ v).mul_right))
    ((ps.continuous.mul gd.continuous).integrable_of_hasCompactSupport pc.mul_right)
    ((ps.continuous.mul gs.continuous).integrable_of_hasCompactSupport pc.mul_right)
    (fun _ _=>ps.differentiable (by simp) _) (fun _ _=>gs.differentiable (by simp) _)
  have diff(x:E):dir g v x=(m+1:ℕ)*(f x)^m*dir f v x:=by
    have D:=((s.differentiable (by simp) x).hasFDerivAt.pow (m+1)).fderiv
    change fderiv ℝ (fun x=>f x^(m+1)) x v=_
    simp [D,dir]
  have simp1(x:E):P x*dir g v x=((m+1:ℕ):ℂ)*(f x^m*A x):=by
    rw [diff];change A x / dir f v x * _ = _
    by_cases z:A x=0
    · simp [z]
    · have nz:=ok x (subset_tsupport A (mem_support.mpr z));field_simp
  rw [moment,←integral_const_mul]
  calc _=∫x,P x*fderiv ℝ g x v ∂μ:=integral_congr_ae (ae_of_all _ (fun x=>(simp1 x).symm))
       _=_:=hIBP.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ (fun x=>mul_comm _ _))))
#print axioms kernel_ibp
end
end LQG.SpinFoam.KernelIBP
