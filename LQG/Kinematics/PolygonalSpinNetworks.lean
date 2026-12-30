import LQG.Kinematics.PolygonalGaussChart
import LQG.Kinematics.InvariantSpinBasis
/-! The gauge-invariant polygonal AL Hilbert space is the closed span of
finite embedded SU(2) spin networks, with true local invariant tensor
multiplicities. The raw collection across refinements is redundant, not
advertised as an orthonormal basis. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory Spin.Block
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

abbrev NetworkIndex := (J : Finset Segment) × Index (chart J)
def cylindricalNetwork (k : NetworkIndex) : Wilson.fixedSpace :=
  ⟨finitePull k.1 (network (chart k.1) k.2).val,finite_to_invariant _ (network _ _).property⟩

theorem eq_zero_of_waves (v : GlobalH) (h : ∀ q,inner ℂ (wave q) v=0) : v=0 := by
  let T := innerSL ℂ v
  have incl : waves ≤ T.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨q,rfl⟩
    exact inner_eq_zero_symm.mp (h q)
  have all := waves.topologicalClosure_minimal incl T.isClosed_ker
  rw [packets_total] at all
  have z : inner ℂ v v=0 := all (show v∈⊤ from trivial)
  exact inner_self_eq_zero.mp z

theorem invisible_chart (v : Wilson.fixedSpace) (J : Finset Segment)
    (h : ∀ p:Index (chart J),inner ℂ (cylindricalNetwork ⟨J,p⟩) v=0) : chartAdj J v.val=0 := by
  let w : (chart J).gaussSpace := ⟨chartAdj J v,invariant_to_finite J v.property⟩
  have c (p : Index (chart J)) : inner ℂ (network (chart J) p) w=0 := by
    change inner ℂ ((network (chart J) p).val) (chartAdj J v.val)=0
    rw [chartAdj_inner]; exact h p
  have eq := graph_invariant_parseval (chart J) w
  simp only [c,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at eq
  have z : w=0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero eq.symm)
  exact congrArg Subtype.val z

theorem invariant_networks_total :
    (Submodule.span ℂ (Set.range cylindricalNetwork)).topologicalClosure=⊤ := by
  letI : CompleteSpace Wilson.fixedSpace := Wilson.fixed_closed.completeSpace_coe
  let K := Submodule.span ℂ (Set.range cylindricalNetwork)
  apply K.topologicalClosure_eq_top_iff.mpr; apply bot_unique
  intro v hv
  have h (q : NetworkIndex) : inner ℂ (cylindricalNetwork q) v=0 :=
    (K.mem_orthogonal v).mp hv _ (Submodule.subset_span ⟨q,rfl⟩)
  have zer := eq_zero_of_waves v.val (fun q => by
    change inner ℂ (finitePull q.1 (Spin.PW.state _ q.2)) v.val=0
    rw [← chartAdj_inner,invisible_chart v q.1 (fun p=>h ⟨q.1,p⟩),inner_zero_right])
  change v=0; exact Subtype.ext zer

#print axioms invisible_chart
#print axioms invariant_networks_total
end LQG.Kinematics.Graph.PL
