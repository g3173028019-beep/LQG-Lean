import LQG.Kinematics.IntrinsicAnalyticSurfaceFlux
/-! The clock on an ambient image of a carrier is an auxiliary choice.
Its real change of parameter is an actual homeomorphism (analytic with
analytic inverse), not the identity or an assumed orientation-preserver. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL Set
set_option backward.isDefEq.respectTransparency false
def pushLevel (F:Diff) (S:Curved.Level):Curved.Level where
  F:=S.F ∘ F.val.symm
  analytic:=S.analytic.comp F.property.2 (mapsTo_univ _ _)
def pushProfile (F:Diff) (h:Point→SU2):Point→SU2:=h ∘ F.val.symm
theorem inverse_mem (F:Diff) {c:Carrier} {y:Point} (hy:y∈(image F c).val):F.val.symm y∈c.val:=by
  obtain ⟨x,hx,rfl⟩:=hy;simpa
def forward (F:Diff) (c:Carrier) (x:ℝ):ℝ:=(chart (image F c)).clock (F.val ((chart c).path x))
def backward (F:Diff) (c:Carrier) (y:ℝ):ℝ:=(chart c).clock (F.val.symm ((chart (image F c)).path y))
theorem forward_path (F:Diff) (c:Carrier) (x:ℝ):(chart (image F c)).path (forward F c x)=F.val ((chart c).path x):=eval _ (point_image F (path_in c x))
theorem backward_path (F:Diff) (c:Carrier) (x:ℝ):(chart c).path (backward F c x)=F.val.symm ((chart (image F c)).path x):=eval _ (inverse_mem F (path_in _ x))
theorem forward_analytic (F:Diff) (c:Carrier):AnalyticOnNhd ℝ (forward F c) univ:=(chart (image F c)).analytic_clock.comp (F.property.1.comp (chart c).analytic_path (mapsTo_univ _ _)) (mapsTo_univ _ _)
theorem backward_analytic (F:Diff) (c:Carrier):AnalyticOnNhd ℝ (backward F c) univ:=(chart c).analytic_clock.comp (F.property.2.comp (chart (image F c)).analytic_path (mapsTo_univ _ _)) (mapsTo_univ _ _)
def changeClock (F:Diff) (c:Carrier):ℝ≃ₜℝ where
  toFun:=forward F c
  invFun:=backward F c
  left_inv x:=by unfold backward;rw [forward_path,Homeomorph.symm_apply_apply,Chart.read]
  right_inv x:=by unfold forward;rw [backward_path,Homeomorph.apply_symm_apply,Chart.read]
  continuous_toFun:=continuousOn_univ.mp (forward_analytic F c).continuousOn
  continuous_invFun:=continuousOn_univ.mp (backward_analytic F c).continuousOn
theorem clocks_height (F:Diff) (S:Curved.Level) (c:Carrier) (t:ℝ):
    Curved.height (level S c) template t=Curved.height (level (pushLevel F S) (image F c)) template (changeClock F c t):=by
  change S.F ((chart c).path t)=S.F (F.val.symm ((chart (image F c)).path (forward F c t)))
  rw [forward_path,Homeomorph.symm_apply_apply]
theorem clocks_profile (F:Diff) (h:Point→SU2) (c:Carrier) (t:ℝ):
    profile h c (Curved.aSite template t)=profile (pushProfile F h) (image F c) (Curved.aSite template (changeClock F c t)):=by
  change h ((chart c).path t)=h (F.val.symm ((chart (image F c)).path (forward F c t)))
  rw [forward_path,Homeomorph.symm_apply_apply]
theorem at_move (F:Diff) (c:Carrier) (s t:ℝ):
    (atPoint c s t).move F=atPoint (image F c) (changeClock F c s) (changeClock F c t):=by
  apply Arc.ext
  · rfl
  · exact (forward_path F c s).symm
  · exact (forward_path F c t).symm
#print axioms changeClock
#print axioms clocks_height
#print axioms at_move
end LQG.Kinematics.Graph.AnalyticLines.Slices
