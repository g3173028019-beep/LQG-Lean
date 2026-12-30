import LQG.Kinematics.NonseparableGaussAnalyticDiff
/-! Operational strengthening: the Gauss-plus-spatial-Diff overlap of one
fixed five-petal wave with the whole real family vanishes outside a finite
set of parameter values, even after forgetting every artificial petal
number. The diagonal norm always remains strictly positive. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set Orbits
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem finite_overlaps (s:ℝ):Set.Finite {t:ℝ|form (witness t) (witness s)≠0}:=by
  let O:Finset Orbits.Class:=(coeff (witness s)).support.image cls
  let P (o:Orbits.Class):Set ℝ:={t|rig (witness t) o≠0}
  have fin:(⋃o∈(O:Set Orbits.Class),P o).Finite:=O.finite_toSet.biUnion (fun o _=>finite_per_orbit o)
  apply fin.subset;intro t hit;by_contra outside
  apply hit;rw [by_cosets,lp.inner_eq_tsum]
  have term (o:Orbits.Class):inner ℂ (rig (witness t) o) (rig (witness s) o)=0:=by
    by_cases z:rig (witness s) o=0
    · rw [z,inner_zero_right]
    · obtain ⟨m,hm,e⟩:=contributes (show reduce (coeff (witness s)) o≠0 from z)
      have oo:o∈O:=Finset.mem_image.mpr ⟨m,hm,e⟩
      have zt:rig (witness t) o=0:=by
        by_contra ne;exact outside (mem_iUnion_of_mem o (mem_iUnion_of_mem oo ne))
      rw [zt,inner_zero_left]
  simp only [term,tsum_zero]
theorem positive_norm (s:ℝ):0<(form (witness s) (witness s)).re:=by
  rw [by_cosets];exact (re_inner_self_pos (𝕜:=ℂ)).mpr (survives_five s)
#print axioms finite_overlaps
#print axioms positive_norm
end LQG.Kinematics.Graph.AnalyticLines.Tangents
