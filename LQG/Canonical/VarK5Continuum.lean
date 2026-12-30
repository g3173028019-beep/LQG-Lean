import LQG.Canonical.VarK5State
import LQG.Canonical.VarK5Embedding
import LQG.Kinematics.SpatialGraphLift

/-! The selected directed spin network is a nonzero actual state of the
continuum PL Gauss Hilbert space. This is not a normalizable commutator
bra: the distributional off-shell test remains a different object. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.PL
open LQG.Geometry.FluxTetrahedron
theorem straight_only {a b j:P} (hab:a≠b) (h:realPoint j∈carrier (realPoint a) (realPoint b)):
    j=a ∨ j=b:=by
  by_contra bad
  push Not at bad
  have plenty:∀a b j:P,∃k:P,k≠a ∧ k≠b ∧ k≠j:=by decide
  obtain ⟨k,hka,hkb,hkj⟩:=plenty a b j
  have D:=all_vertices_GR a b j k hab.symm bad.1 hka (Ne.symm bad.2) hkb.symm hkj.symm
  obtain ⟨t,ht⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have line:realPoint j-realPoint a=t •(realPoint b-realPoint a):=by
    rw [←ht,AffineMap.lineMap_apply_module'];abel
  apply D;rw [line];unfold jac
  simp only [map_smul,LinearMap.smul_apply,dotProduct_smul,dot_self_cross,smul_zero]
theorem axes:Function.Injective (Lift.axis Γ realPoint):=by
  intro e f he
  have h:carrier (realPoint (Γ.source e)) (realPoint (Γ.target e))=
      carrier (realPoint (Γ.source f)) (realPoint (Γ.target f)):=he
  have hs:realPoint (Γ.source e)∈carrier (realPoint (Γ.source f)) (realPoint (Γ.target f)):=by
    rw [←h];exact left_mem_affineSpan_pair _ _ _
  have ht:realPoint (Γ.target e)∈carrier (realPoint (Γ.source f)) (realPoint (Γ.target f)):=by
    rw [←h];exact right_mem_affineSpan_pair _ _ _
  have ha:=straight_only (ordered_link f).ne hs;have hb:=straight_only (ordered_link f).ne ht
  have he':=ordered_link e;have hf':=ordered_link f
  apply links_inj
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (he'.ne (ha.trans hb.symm)).elim
  · exact Prod.ext ha hb
  · exact (he'.not_ge (by rw [ha,hb];exact hf'.le)).elim
  · exact (he'.ne (ha.trans hb.symm)).elim
theorem end_ne (e:Links):(Lift.edge Γ realPoint e).1≠(Lift.edge Γ realPoint e).2:=
  fun h=>(ordered_link e).ne (position_inj h)
def continuum:GlobalH:=Lift.lift Γ realPoint axes end_ne physical.val
theorem continuum_fixed:continuum∈Wilson.fixedSpace:=Lift.lift_fixed Γ realPoint axes end_ne physical
theorem continuum_nonzero:continuum≠0:=by
  intro h
  have h':(Lift.lift Γ realPoint axes end_ne) physical.val=(Lift.lift Γ realPoint axes end_ne) 0:=by rw [map_zero];exact h
  exact physical_state (Subtype.ext ((Lift.lift Γ realPoint axes end_ne).injective h'))
#print axioms axes
#print axioms continuum_fixed
#print axioms continuum_nonzero
end
end LQG.Canonical.VarTetra.Parent.K5
