import LQG.SpinFoam.ReggeGroupCoordinates
import LQG.SpinFoam.ReggeJointCoordinate

/-! An actual coordinate inverse and physical group cutoff. It is a
measurable bounded function on Haar space and is identically one on
a neighborhood of the selected signed group-frame center when supplied
a coordinate bump with a unit plateau. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix MeasureTheory Set Filter LightlikePort Metric
open scoped Topology
noncomputable section
def groupCell(S:CriticalConfiguration):Set (Fin 4→Frame):=univ.pi (fun i=>groupPatch (S.reference i))
def readAll(S:CriticalConfiguration)(G:Fin 4→Frame):Fin 4→Triple:=fun i=>tripleEquiv.symm (readNode (S.reference i) (G i))
theorem cell_open(S:CriticalConfiguration):IsOpen S.groupCell:=isOpen_set_pi Set.finite_univ (fun i _=>groupPatch_open _)
theorem cell_center(S:CriticalConfiguration):S.reference∈S.groupCell:=fun _ _=>center_mem_groupPatch _
theorem readAll_meas(S:CriticalConfiguration):Measurable S.readAll:=
  Measurable.of_eval (fun i=>tripleEquiv.symm.measurable.comp ((read_meas _).comp (measurable_pi_apply i)))
theorem readAll_cont(S:CriticalConfiguration){G:Fin 4→Frame}(h:G∈S.groupCell):ContinuousAt S.readAll G:=by
  apply continuousAt_pi.mpr;intro i
  have C:Continuous (fun q:C3=>tripleEquiv.symm q):=(continuous_apply 2).prodMk ((continuous_apply 0).prodMk (continuous_apply 1))
  have E:ContinuousAt (fun X:Fin 4→Frame=>X i) G:=(continuous_apply i).continuousAt
  have R:ContinuousAt (readNode (S.reference i)) (G i):=read_cont_at _ (h i (mem_univ _))
  exact C.continuousAt.comp_of_eq (R.comp_of_eq E rfl) rfl
theorem chart_self(X:Frame):shiftedChart X 0=X:=by
  have z:adjCoords 0=0:=by rw [adj_formula];ext i;fin_cases i <;>simp
  have o:nodeChart 0=1:=by apply Subtype.ext;rw [nodeChart,triangular_bruhat];ext i j;fin_cases i <;>fin_cases j <;>norm_num [raw,h,hi,toJet,Matrix.one_apply]
  simp [shiftedChart,z,o]
theorem strip_zero:(0:C3)∈chartStrip:=⟨by simpa using neg_lt_zero.mpr Real.pi_pos,by simpa using Real.pi_pos⟩
theorem read_center(S:CriticalConfiguration):S.readAll S.reference=0:=by
  funext i;change tripleEquiv.symm (readNode (S.reference i) (S.reference i))=0
  nth_rw 2 [←chart_self (S.reference i)];rw [read_chart _ strip_zero];rfl
theorem read_truth(S:CriticalConfiguration){q:Fin 4→Triple}(hs:q∈tripleStrip):
   S.readAll (moveNodes S q)=q:=by
  funext i;change tripleEquiv.symm (readNode _ (shiftedChart _ (tripleEquiv (q i))))=q i
  have I:tripleEquiv (q i)∈chartStrip:=hs i (mem_univ _)
  exact (congrArg tripleEquiv.symm (read_chart (S.reference i) I)).trans (tripleEquiv.symm_apply_apply _)
theorem cell_reads_inside(S:CriticalConfiguration){G:Fin 4→Frame}(h:G∈S.groupCell):S.readAll G∈tripleStrip:=by
  intro i _;change tripleEquiv (tripleEquiv.symm (readNode (S.reference i) (G i)))∈chartStrip
  rw [tripleEquiv.apply_symm_apply];exact br_read_in _ (h i (mem_univ _))
theorem return_group(S:CriticalConfiguration){G:Fin 4→Frame}(h:G∈S.groupCell):moveNodes S (S.readAll G)=G:=by
  funext i;change shiftedChart _ (tripleEquiv (tripleEquiv.symm (readNode _ (G i))))=_
  rw [tripleEquiv.apply_symm_apply];exact chart_read _ (h i (mem_univ _))
theorem moved_inside(S:CriticalConfiguration){q:Fin 4→Triple}(h:q∈tripleStrip):moveNodes S q∈S.groupCell:=by
  intro i _
  have hq:orderTriple (q i)∈chartStrip:=h i (mem_univ _)
  let a:=adjCoords (orderTriple (q i))
  change bruhatCoords ((nodeChart a*S.D.frame i.succ)*(S.D.frame i.succ)⁻¹)∈brCoords '' chartStrip
  rw [mul_inv_cancel_right,nodeChart,bruhatCoords_bruhat (show brCoords a 2≠0 from Complex.exp_ne_zero _)]
  exact ⟨a,(adj_strip _).mpr hq,rfl⟩
def groupWindow(S:CriticalConfiguration)(A:(Fin 4→Triple)→ℝ)(G:Fin 4→Frame):ℝ:=
  S.groupCell.indicator (fun G=>A (S.readAll G)) G
theorem window_meas(S:CriticalConfiguration){A:(Fin 4→Triple)→ℝ}(am:Measurable A):Measurable (S.groupWindow A):=(am.comp S.readAll_meas).indicator S.cell_open.measurableSet
theorem window_coord(S:CriticalConfiguration)(A:(Fin 4→Triple)→ℝ){q:Fin 4→Triple}(h:q∈tripleStrip):
    S.groupWindow A (moveNodes S q)=A q:=by rw [groupWindow,indicator_of_mem (S.moved_inside h),S.read_truth h]
theorem window_plateau(S:CriticalConfiguration){A:(Fin 4→Triple)→ℝ}(on:A=ᶠ[𝓝 0] 1):
    S.groupWindow A=ᶠ[𝓝 S.reference] 1:=by
  have T:Tendsto S.readAll (𝓝 S.reference) (𝓝 0):=S.read_center ▸ S.readAll_cont S.cell_center
  filter_upwards [S.cell_open.mem_nhds S.cell_center,T.eventually on] with G g inside
  rw [groupWindow,indicator_of_mem g];exact inside
#print axioms return_group
#print axioms window_coord
#print axioms window_plateau
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
