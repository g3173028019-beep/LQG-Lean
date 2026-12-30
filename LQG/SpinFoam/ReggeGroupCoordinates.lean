import LQG.SpinFoam.PhysicalGroupTriple
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Both directions of the actual group chart and its open physical image:
a translated Bruhat cell with the single principal-log cut removed.
Consequently a small compact coordinate bump can serve as a genuine
physical group cutoff, equal to one near its own center. -/
namespace LQG.SpinFoam.GroupHessian
open Set Complex Matrix LightlikePort MeasureTheory
open scoped Topology
noncomputable section
def brInverse(x:C3):C3:=![x 0/x 2,x 1/x 2,-Complex.log (x 2)]
theorem inverse_br{q:C3}(h:q∈chartStrip):brInverse (brCoords q)=q:=by
  have L:Complex.log (diagExp q)= -(q 2):=Complex.log_exp (by rw [neg_im];linarith [h.2]) (by rw [neg_im];linarith [h.1])
  ext i;fin_cases i <;>simp [brInverse,brCoords,Complex.exp_ne_zero (-(q 2)),L,show diagExp q≠0 from Complex.exp_ne_zero _]
theorem br_inverse{x:C3}(h:x 2∈slitPlane):brCoords (brInverse x)=x:=by
  have nz:=slitPlane_ne_zero h
  have E:diagExp (brInverse x)=x 2:=by simp [diagExp,brInverse,exp_log nz]
  change ![brInverse x 0*diagExp (brInverse x),brInverse x 1*diagExp (brInverse x),diagExp (brInverse x)]=x
  rw [E];ext i;fin_cases i <;>simp [brInverse,nz]
theorem br_image:brCoords '' chartStrip={x:C3|x 2∈slitPlane}:=by
  ext x;constructor
  · rintro ⟨a,ha,rfl⟩
    apply expOpenPartialHomeomorph.map_source
    change -Real.pi<(-(a 2)).im ∧ (-(a 2)).im<Real.pi
    rw [Complex.neg_im];constructor <;>linarith [ha.1,ha.2]
  · intro h;have inner:=expOpenPartialHomeomorph.map_target h
    change -Real.pi<(Complex.log (x 2)).im ∧ (Complex.log (x 2)).im<Real.pi at inner
    exact ⟨brInverse x,by change -Real.pi<(-(Complex.log (x 2))).im ∧ (-(Complex.log (x 2))).im<Real.pi;rw [Complex.neg_im];constructor <;>linarith [inner.1,inner.2],br_inverse h⟩
theorem groupPatch_eq(X:Frame):groupPatch X={g:Frame|(g*X⁻¹).val 1 1∈slitPlane}:=by
  unfold groupPatch nodePatch;rw [br_image];rfl
theorem groupPatch_open(X:Frame):IsOpen (groupPatch X):=by
  rw [groupPatch_eq];exact isOpen_slitPlane.preimage (((show Continuous (fun g:Frame=>g.val) from continuous_subtypeVal).matrix_elem 1 1).comp (continuous_id.mul_const X⁻¹))
theorem center_mem_groupPatch(X:Frame):X∈groupPatch X:=by rw [groupPatch_eq];change (X*X⁻¹).val 1 1∈slitPlane;simp
def readNode(X g:Frame):C3:=adjCoords (brInverse (bruhatCoords (g*X⁻¹)))
theorem br_read_in(X:Frame){g:Frame}(inP:g∈groupPatch X):readNode X g∈chartStrip:=by
  obtain ⟨u,hu,eq⟩:=inP
  apply (adj_strip _).mpr
  rw [←eq,inverse_br hu];exact hu
theorem chart_read(X:Frame){g:Frame}(inside:g∈groupPatch X):shiftedChart X (readNode X g)=g:=by
  have slit:(g*X⁻¹).val 1 1∈slitPlane:=by rwa [groupPatch_eq] at inside
  have d:bruhatCoords (g*X⁻¹) 2∈slitPlane:=slit
  simp only [shiftedChart,readNode,adj_inv,nodeChart,br_inverse d,bruhat_bruhatCoords (slitPlane_ne_zero slit),inv_mul_cancel_right]
theorem read_chart(X:Frame){q:C3}(inside:q∈chartStrip):readNode X (shiftedChart X q)=q:=by
  simp only [readNode,shiftedChart,mul_inv_cancel_right,nodeChart,bruhatCoords_bruhat (show brCoords (adjCoords q) 2≠0 from Complex.exp_ne_zero _),inverse_br ((adj_strip _).mpr inside),adj_inv]
theorem read_meas(X:Frame):Measurable (readNode X):=by
  unfold readNode
  have B:Measurable brInverse:=by apply Measurable.of_eval;intro i;fin_cases i <;>simp [brInverse] <;>fun_prop
  exact adj_volume.measurable.comp (B.comp (bru_coords_meas.comp (measurable_id.mul_const _)))
theorem read_cont_at(X:Frame){g:Frame}(inside:g∈groupPatch X):ContinuousAt (readNode X) g:=by
  have slit:(g*X⁻¹).val 1 1∈slitPlane:=by rwa [groupPatch_eq] at inside
  have h(i:Fin 3):Continuous (fun g:Frame=>bruhatCoords (g*X⁻¹) i):=by
    have H(a b:Fin 2):Continuous (fun g:Frame=>(g*X⁻¹).val a b):=((show Continuous (fun g:Frame=>g.val) from continuous_subtypeVal).matrix_elem a b).comp (continuous_id.mul_const _)
    fin_cases i <;>apply H
  have nz:bruhatCoords (g*X⁻¹) 2≠0:=slitPlane_ne_zero slit
  apply continuousAt_pi.mpr;intro i;fin_cases i
  · exact continuous_conj.continuousAt.comp ((h 1).continuousAt.div (h 2).continuousAt nz)
  · exact continuous_conj.continuousAt.comp ((h 0).continuousAt.div (h 2).continuousAt nz)
  · have good:bruhatCoords (g*X⁻¹) 2∈slitPlane:=slit
    have logC:ContinuousAt (fun a:Frame=>Complex.log (bruhatCoords (a*X⁻¹) 2)) g:=(h 2).continuousAt.clog good
    exact continuous_conj.continuousAt.comp logC.neg
#print axioms read_chart
#print axioms chart_read
#print axioms read_cont_at
end
end LQG.SpinFoam.GroupHessian
