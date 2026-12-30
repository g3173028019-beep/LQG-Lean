import LQG.Kinematics.AnalyticPolynomialSpinPackets
/-! In a separable subspace of the orbit ℓ² space, only countably many
geometric orbits can appear with nonzero amplitude in *any* vector in
that subspace. No countability of the ambient orbit set is assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
theorem countable_coordinates (v:Physical):(Function.support (v:Class→ℂ)).Countable:=by
  have h:=(v.memℓp.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)).countable_support
  apply h.mono;intro o ho
  have nz:v o≠0:=ho
  change ‖v o‖^(2:ℝ≥0∞).toReal≠0;simp [nz]
theorem separable_carrier (S:Submodule ℂ Physical) [TopologicalSpace.SeparableSpace S]:
    ∃R:Set Class,R.Countable ∧ ∀v:S,Function.support (v.val:Class→ℂ)⊆R:=by
  obtain ⟨D,count,dense⟩:=TopologicalSpace.exists_countable_dense S
  let R:Set Class:=⋃v∈D,Function.support (v.val:Class→ℂ)
  refine ⟨R,count.biUnion (fun v _=>countable_coordinates v.val),?_⟩
  intro v o ho;by_contra h
  have zero:∀d∈D,(d:S).val o=0:=by
    intro d hd;by_contra ne;exact h (mem_iUnion_of_mem d (mem_iUnion_of_mem hd (show o∈Function.support (d.val:Class→ℂ) from ne)))
  have ct:Continuous (fun d:S=>d.val o):=(lp.lipschitzWith_one_eval 2 o).continuous.comp continuous_subtype_val
  have cl:IsClosed {d:S|d.val o=0}:=isClosed_eq ct continuous_const
  exact ho ((closure_minimal (show D⊆{d:S|d.val o=0} from fun _ hd=>zero _ hd) cl) (dense v))
#print axioms countable_coordinates
#print axioms separable_carrier
end LQG.Kinematics.Graph.AnalyticLines.Orbits
