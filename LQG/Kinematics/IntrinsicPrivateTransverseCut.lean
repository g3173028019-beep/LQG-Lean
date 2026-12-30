import LQG.Kinematics.FiniteAnalyticLineCrossings
import LQG.Kinematics.FullAnalyticDiffSurfaceCovariance
import Mathlib.Order.Interval.Set.Infinite
/-! Every actual compact cell on an intrinsic analytic graph admits a
private transverse puncture. The defining hypersurface is the level of
a genuine ambient analytic left clock, so its pullback has derivative one;
putting a puncture off all other carriers excludes their tangencies too. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.PrivateCut
open PL Set MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def bad (D:Finset Carrier) (c:Carrier) (a b:ℝ):Finset ℝ:=(D.erase c).biUnion (fun d=>if ne:c≠d then (compact_crossings ne (Icc a b) isCompact_Icc).toFinset else ∅)
theorem exists_site (D:Finset Carrier) (c:Carrier) {a b:ℝ} (ab:a<b):
    ∃x∈Ioo a b,∀d∈D,d≠c→(chart c).path x∉d.val:=by
  obtain ⟨x,hx,safe⟩:=(Ioo_infinite ab).exists_notMem_finset (bad D c a b)
  refine ⟨x,hx,?_⟩;intro d hd ne hit;apply safe;apply Finset.mem_biUnion.mpr
  refine ⟨d,Finset.mem_erase.mpr ⟨ne,hd⟩,?_⟩;simp only [dif_pos ne.symm,Set.Finite.mem_toFinset]
  exact ⟨⟨hx.1.le,hx.2.le⟩,hit⟩
def slice (c:Carrier) (x:ℝ):Curved.Level where
  F p:=(chart c).clock p-x
  analytic:=(chart c).analytic_clock.sub analyticOnNhd_const
theorem slice_height (c:Carrier) (x t:ℝ):Curved.height (Slices.level (slice c x) c) Slices.template t=t-x:=
  congrArg (fun z:ℝ=>z-x) ((chart c).read t)
theorem normal_nondegenerate (c:Carrier) (x:ℝ):fderiv ℝ (slice c x).F ((chart c).path x) ≠ 0:=by
  have deriv:HasDerivAt ((slice c x).F ∘ (chart c).path) 1 x:=by
    have eq:(slice c x).F ∘ (chart c).path=(fun t:ℝ=>t-x):=funext (fun t=>congrArg (fun z:ℝ=>z-x) ((chart c).read t))
    rw [eq];exact (hasDerivAt_id x).sub_const x
  have chain:=((slice c x).analytic _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt x (((chart c).analytic_path _ (mem_univ _)).differentiableAt.hasDerivAt)
  intro z;have eq:=deriv.unique chain;rw [z] at eq;simp at eq
theorem physical_cell_site {I:Type*} [Fintype I] (M:Mesh I) (j:M.Edges):
    ∃t∈Ioo (M.time j.1 j.2.castSucc) (M.time j.1 j.2.succ),
      fderiv ℝ (slice (M.lines j.1) t).F ((chart (M.lines j.1)).path t)≠0 ∧
      ∀i:I,i≠j.1→(chart (M.lines j.1)).path t∉(M.lines i).val:=by
  obtain ⟨t,ht,p⟩:=exists_site (Finset.univ.image M.lines) (M.lines j.1) ((M.time j.1).strictMono Fin.castSucc_lt_succ)
  exact ⟨t,ht,normal_nondegenerate _ _,fun i ne=>p _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (M.lines.injective.ne ne)⟩
#print axioms exists_site
#print axioms normal_nondegenerate
#print axioms physical_cell_site
end LQG.Kinematics.Graph.AnalyticLines.PrivateCut
