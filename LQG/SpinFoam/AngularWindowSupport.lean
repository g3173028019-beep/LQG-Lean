import LQG.SpinFoam.ResolvedAffineField
import LQG.SpinFoam.ProjectiveBochnerAtlas

/-! Fixed affine chart test windows survive repeated physical weighted
adjoints. No derivative of the external-frame cutoff is taken. On the
resolved variables all amplitudes stay inside the same angular disk,
even if the underlying Lorentz frames escape to infinity. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Set Filter Metric Complex
open scoped Topology ContDiff
noncomputable section
def strip:Set V:={x:V|‖(ray x 0).2‖≤2}
theorem strip_closed:IsClosed strip:=isClosed_le (cray 0).snd.norm continuous_const
def window(F:V→ℂ):Prop:=tsupport F ⊆strip
theorem window_of_vanish {F:V→ℂ}(h:∀x∉strip,F x=0):window F:=by
  apply strip_closed.closure_subset_iff.mpr
  intro x hx;by_contra no;exact hx (h x no)
theorem window_zero{F:V→ℂ}(win:window F){x:V}(out:x∉strip):F x=0:=by
  by_contra ne;exact out (win (subset_tsupport F ne))
theorem adjoint_window(w:Spinor)(U:V→ℂ){F:V→ℂ}(wf:window F):window (adjoint w U F):=by
  apply window_of_vanish;intro x out
  have sub:tsupport (fun y=>U y*F y)⊆tsupport F:=tsupport_mul_subset_right
  have h:x∉tsupport (fun y=>U y*F y):=fun e=>out (wf (sub e))
  rw [adjoint,fderiv_of_notMem_tsupport ℝ h,window_zero wf out];simp
def totalAdj(w v:Spinor)(U W:V→ℂ)(F:V→ℂ)(x:V):ℂ:=adjoint w U F x+adjoint v W F x
theorem iter_windows(w v:Spinor){U W F:V→ℂ}(su:ContDiff ℝ ∞ U)(sw:ContDiff ℝ ∞ W)(sf:ContDiff ℝ ∞ F)(wf:window F)(k:ℕ):
    ContDiff ℝ ∞ ((totalAdj w v U W)^[k] F) ∧ window ((totalAdj w v U W)^[k] F):=by
  induction k with
  | zero=>exact ⟨sf,wf⟩
  | succ k h=>
    rw [Function.iterate_succ_apply']
    refine ⟨(smoothAdj w su h.1).add (smoothAdj v sw h.1),?_⟩
    apply window_of_vanish;intro x out
    rw [totalAdj,window_zero (adjoint_window w U h.2) out,window_zero (adjoint_window v W h.2) out,add_zero]
def liftWindow(b:ℂ→ℝ)(x:V):ℂ:=(b (ray x 0).2:ℂ)
theorem lift_window{b:ℂ→ℝ}(sb:ContDiff ℝ ∞ b)(supp:tsupport b⊆closedBall 0 2):
    ContDiff ℝ ∞ (liftWindow b) ∧ window (liftWindow b):=by
  refine ⟨smLift (sb.comp (smRay 0).snd),?_⟩
  apply window_of_vanish;intro x out
  have z:b (ray x 0).2=0:=by
    by_contra ne
    exact out (by simpa [strip,Metric.mem_closedBall] using supp (subset_tsupport b ne))
  simp [liftWindow,z]
#print axioms iter_windows
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
