import LQG.SpinFoam.ReggeAdjointVolume
import LQG.SpinFoam.ReggeProjectiveMeasure

/-! Fixed-frame product measure of the local Lorentzian vertex. No flat
auxiliary angular measure appears: all ten inverse norm products are
included along with the four exact Haar chart factors. The cutoff contains
an open neighborhood of the saddle, stays in all logarithm strips and
has bounded density (no global boundedness of a chart weight is assumed). -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset Set LightlikePort
open scoped Topology BigOperators
noncomputable section
def orderTriple(t:Triple):C3:=![t.2.1,t.2.2,t.1]
theorem orderJet(t:Triple):toJet (orderTriple t)=readTriple t:=rfl
namespace CriticalConfiguration
variable (S:CriticalConfiguration)
theorem actual_node_chart(i:Tet)(q:LieDomain):
   nodeChart (adjCoords (orderTriple (node q i)))*S.D.frame i = S.movingFrame i q:=by
  apply Subtype.ext
  change (nodeChart (adjCoords (orderTriple (node q i)))).val*(S.D.frame i).val=
    (raw 1 (readTriple (node q i)) 1)ᴴ * (S.D.frame i).val
  rw [adj_node,nodeChart,triangular_bruhat,orderJet]
attribute [local irreducible] faceVolume ray ends movingFrame
def measureDensity(q:LieDomain):ℝ:=(∏i:Fin 4,nodeWeight (orderTriple (q.1 i)))*∏e:Face,S.faceVolume e q
theorem measureDensity_pos(q:LieDomain):0<S.measureDensity q:=by
  unfold measureDensity
  apply mul_pos
  · apply prod_pos;intro i hi;exact Real.exp_pos _
  · apply prod_pos;intro e he;exact S.faceVolume_pos e q
theorem measureDensity_cont:Continuous S.measureDensity:=by
  have each(i:Fin 4):Continuous (fun q:LieDomain=>nodeWeight (orderTriple (q.1 i))):=by
    change Continuous (fun q:LieDomain=>Real.exp (-4*((q.1 i).1).re));fun_prop
  exact (continuous_finsetProd (f:=fun i (q:LieDomain)=>nodeWeight (orderTriple (q.1 i))) univ (fun i _=>each i)).mul (continuous_finsetProd (f:=S.faceVolume) univ (fun e _=>S.faceVolume_cont e))
attribute [local irreducible] measureDensity
def localPatch:Set LieDomain:={q | ‖q‖ < 1 ∧ S.measureDensity q<2*S.measureDensity 0 ∧ ∀i:Fin 4,orderTriple (q.1 i)∈chartStrip}
theorem patch_open:IsOpen S.localPatch:=by
  change IsOpen ({q:LieDomain | ‖q‖<1} ∩ ({q:LieDomain | S.measureDensity q<2*S.measureDensity 0} ∩ {q:LieDomain|∀i:Fin 4,orderTriple (q.1 i)∈chartStrip}))
  apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
  apply IsOpen.inter (isOpen_lt S.measureDensity_cont continuous_const)
  rw [Set.setOf_forall];apply isOpen_iInter_of_finite;intro i
  apply chart_strip_open.preimage
  exact continuous_pi (fun j=>by fin_cases j <;>simp [orderTriple] <;>fun_prop)
theorem zero_patch:(0:LieDomain)∈S.localPatch:=by
  change _ ∧ _ ∧ _
  refine ⟨by simp,by linarith only [S.measureDensity_pos (0:LieDomain)],fun i=>?_⟩
  change -Real.pi<(0:ℂ).im ∧ (0:ℂ).im<Real.pi;simp [Real.pi_pos]
def cutDensity(q:LieDomain):ℂ:=S.localPatch.indicator (fun v=>(S.measureDensity v:ℂ)) q
theorem cut_center:S.cutDensity 0=(S.measureDensity 0:ℂ):=indicator_of_mem S.zero_patch _
theorem cut_meas:Measurable S.cutDensity:=(Complex.continuous_ofReal.comp S.measureDensity_cont).measurable.indicator S.patch_open.measurableSet
theorem cut_cont:ContinuousAt S.cutDensity 0:=by
  apply ContinuousAt.congr (Complex.continuous_ofReal.comp S.measureDensity_cont).continuousAt
  filter_upwards [S.patch_open.mem_nhds S.zero_patch] with q mem;exact (indicator_of_mem mem _).symm
theorem cut_bound(q:LieDomain):‖S.cutDensity q‖ ≤ 2*S.measureDensity 0:=by
  by_cases mem:q∈S.localPatch
  · rw [cutDensity,indicator_of_mem mem,Complex.norm_real,Real.norm_of_nonneg (S.measureDensity_pos _).le];exact mem.2.1.le
  · rw [cutDensity,indicator_of_notMem mem,norm_zero];exact mul_nonneg (by norm_num) (S.measureDensity_pos 0).le
end CriticalConfiguration
#print axioms CriticalConfiguration.actual_node_chart
#print axioms CriticalConfiguration.measureDensity_pos
#print axioms CriticalConfiguration.cut_bound
end
end LQG.SpinFoam.GroupHessian
