import LQG.Kinematics.SpatialAtlasGeometryOnly
/-! On *globally analytic* ambient maps the apparent moving-chart freedom
collapses: the identity theorem propagates any one-sided carrier image along
the entire analytic source. An exact obstruction is consequently visible
to a privileged x-graph foliation, even among perfectly smooth rigid maps. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter GermDiff
set_option backward.isDefEq.respectTransparency false
theorem track_analytic (c:Track):AnalyticOnNhd ℝ (point c) univ:=
  fun t _=>analyticAt_pi_iff.mpr (fun j=>analytic_coord c j t (mem_univ t))
theorem image_analytic (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (c:Track):
    AnalyticOnNhd ℝ (fun t=>F (point c t)) univ:=A.comp (track_analytic c) (Set.mapsTo_univ _ _)
theorem parameter_analytic (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (c d:Track):
    AnalyticOnNhd ℝ (par F c d) univ:=by
  intro t ht;have j:=analyticAt_pi_iff.mp (image_analytic F A c t ht)
  cases d with | X k=>exact j 0 | Y x m b=>exact j 1 | Z x y=>exact j 2
theorem propagate (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) {c d:Track} {r:ℝ} {s:Side}
    (im:∀ᶠt in germ s r,On F c d t):∀t,On F c d t:=by
  obtain ⟨u,h⟩:=open_piece s r im
  intro t;funext j
  have a:AnalyticOnNhd ℝ (fun t=>point d (par F c d t) j) univ:=
    (analytic_coord d j).comp (parameter_analytic F A c d) (Set.mapsTo_univ _ _)
  have b:AnalyticOnNhd ℝ (fun t=>F (point c t) j) univ:=
    fun t ht=>analyticAt_pi_iff.mp (image_analytic F A c t ht) j
  exact congrFun (a.eq_of_eventuallyEq b (h.mono fun t ht=>congrFun ht j)) t
theorem entire_track (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (h:HasGerms F) (c:Track):
    ∃d,∀t,On F c d t:=by obtain ⟨d,im⟩:=h c 0 .right;exact ⟨d,propagate F A im⟩
theorem first_coord (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (h:HasGerms F) (c:Track):
    Function.Injective (fun t=>F (point c t) 0) ∨ ∃a:ℝ,∀t,F (point c t) 0=a:=by
  obtain ⟨d,im⟩:=entire_track F A h c
  cases d with
  | X k=>
    left;intro t u eq;apply point_inj c;apply F.injective
    exact (im t).symm.trans ((congrArg (point (.X k)) eq).trans (im u))
  | Y x m b=>exact Or.inr ⟨x,fun t=>(congrFun (im t) 0).symm⟩
  | Z x y=>exact Or.inr ⟨x,fun t=>(congrFun (im t) 0).symm⟩
theorem total_image (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (B:AnalyticOnNhd ℝ F.symm univ)
    (h:HasGerms F) (k:HasGerms F.symm):Symmetry.Preserves F:=by
  intro c;obtain ⟨d,im⟩:=entire_track F A h c;obtain ⟨j,back⟩:=entire_track F.symm B k d
  have ret (t:ℝ):point j (coord j (point c t))=point c t:=by
    have e:=back (par F c d t);unfold On par at e;change point j (coord j (F.symm (point d (par F c d t))))=F.symm (point d (par F c d t)) at e
    rw [im t,F.symm_apply_apply] at e;exact e
  have eq:j=c:=includes ret;subst j;refine ⟨d,?_⟩;ext x;constructor
  · rintro ⟨t,rfl⟩;exact ⟨F.symm (point d t),⟨_,back t⟩,F.apply_symm_apply _⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩;exact ⟨_,im t⟩
theorem analytic_global (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (B:AnalyticOnNhd ℝ F.symm univ):
    F∈GermDiff.spatial ↔ F∈Symmetry.group:=by
  constructor
  · intro m;obtain ⟨_,_,h,k⟩:=(geometry_only F).mp m
    exact ⟨total_image F A B h k,total_image F.symm B A k h⟩
  · intro m;let p:Symmetry.G:=⟨F,m⟩
    apply (geometry_only F).mpr
    exact ⟨contDiffOn_univ.mp (A.contDiffOn uniqueDiffOn_univ),contDiffOn_univ.mp (B.contDiffOn uniqueDiffOn_univ),fun c r s=>⟨_,Eventually.of_forall (Symmetry.actual p c)⟩,
      fun c r s=>⟨_,Eventually.of_forall (Symmetry.actual p⁻¹ c)⟩⟩
#print axioms first_coord
#print axioms analytic_global
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
