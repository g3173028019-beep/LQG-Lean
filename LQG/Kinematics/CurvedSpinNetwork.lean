import LQG.Kinematics.CurvedGaugeChart
/-! The gauge-invariant Hilbert space in this mixed analytic category is
the closed span of actual finite spin networks. Finite representation
labels include all intertwiner multiplicities, and vertices shared by
curved and straight cells literally coincide. Different refinements
are redundant; no false orthonormality across all graph choices. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.SpinChart
open MeasureTheory PL Spin.Block
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Nets:=(B:Finset Edge) × Index (graph B)
def net (k:Nets):fixed:=⟨pull k.1 (network (graph k.1) k.2).val,to_global _ (network _ _).property⟩
theorem wave_detects (v:Curved.Hilbert) (h:∀p:Mode,inner ℂ (wave p) v=0):v=0:=by
  let T:=innerSL ℂ v
  have inc:waves≤T.ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩;exact inner_eq_zero_symm.mp (h p)
  have all:=waves.topologicalClosure_minimal inc T.isClosed_ker
  rw [total] at all
  exact inner_self_eq_zero.mp (show inner ℂ v v=0 from all (show v∈⊤ from trivial))
theorem invisible (v:fixed) (B:Finset Edge) (h:∀p:Index (graph B),inner ℂ (net ⟨B,p⟩) v=0):adj B v.val=0:=by
  let w:(graph B).gaussSpace:=⟨adj B v,to_chart B v.property⟩
  have c (p:Index (graph B)):inner ℂ (network (graph B) p) w=0:=by
    change inner ℂ ((network (graph B) p).val) (adj B v.val)=0
    rw [adj_inner];exact h p
  have eq:=graph_invariant_parseval (graph B) w
  simp only [c,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at eq
  have z:w=0:=norm_eq_zero.mp (eq_zero_of_pow_eq_zero eq.symm)
  exact congrArg Subtype.val z
theorem gauss_networks_total:(Submodule.span ℂ (Set.range net)).topologicalClosure=⊤:=by
  letI:CompleteSpace fixed:=fixed_closed.completeSpace_coe
  let K:=Submodule.span ℂ (Set.range net)
  apply K.topologicalClosure_eq_top_iff.mpr;apply bot_unique
  intro v hv
  have h (q:Nets):inner ℂ (net q) v=0:=(K.mem_orthogonal v).mp hv _ (Submodule.subset_span ⟨q,rfl⟩)
  have z:=wave_detects v.val (fun q=>by
    change inner ℂ (pull q.1 (Spin.PW.state _ q.2)) v.val=0
    rw [←adj_inner,invisible v q.1 (fun p=>h ⟨q.1,p⟩),inner_zero_right])
  change v=0;exact Subtype.ext z
#print axioms gauss_networks_total
end LQG.Kinematics.Graph.Curved.SpinChart
