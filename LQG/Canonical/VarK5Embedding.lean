import LQG.Canonical.VarK5Graph
import LQG.Canonical.VarParentRegular
import LQG.Kinematics.EmbeddedPolygonalGraph

/-! The concrete five vertices and ten straight edges qualify as a clean
embedded graph of the projective continuum PL connection measure. Thus
their joint holonomy law is exactly Haar, not an assumption of the
Hamiltonian example or only an abstract combinatorial graph law. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.PL LQG.Geometry.FluxTetrahedron
attribute [local instance] Classical.decEq
theorem ordered_link:∀e:Links,Γ.source e<Γ.target e:=by decide
theorem links_inj:Function.Injective (fun e=>((Γ.source e,Γ.target e):P×P)):=by decide
theorem position_inj:Function.Injective realPoint:=by
  have h:Function.Injective zPoint:=by decide
  intro a b e;apply h;funext d
  have eq:=congrFun e d
  change scale*(zPoint a d:ℝ)=scale*(zPoint b d:ℝ) at eq
  exact_mod_cast mul_left_cancel₀ scale_pos.ne' eq
theorem no_inner {a b:P} (hab:a≠b) (j:P):realPoint j∉openSegment ℝ (realPoint a) (realPoint b):=by
  intro h
  by_cases hja:j=a
  · subst j;exact hab (position_inj (left_mem_openSegment_iff.mp h))
  by_cases hjb:j=b
  · subst j;exact hab (position_inj (right_mem_openSegment_iff.mp h))
  have plenty:∀a b j:P,∃k:P,k≠a ∧ k≠b ∧ k≠j:=by decide
  obtain ⟨k,hka,hkb,hkj⟩:=plenty a b j
  have D:=all_vertices_GR a b j k hab.symm hja hka (Ne.symm hjb) hkb.symm hkj.symm
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t,_,ht⟩:=h
  have line:realPoint j-realPoint a=t •(realPoint b-realPoint a):=by
    rw [←ht,AffineMap.lineMap_apply_module'];abel
  apply D;rw [line];unfold jac
  simp only [map_smul,LinearMap.smul_apply,dotProduct_smul,dot_self_cross,smul_zero]
def segment (e:Links):PL.Segment:=(realPoint (Γ.source e),realPoint (Γ.target e))
def segmentSet:Finset PL.Segment:=univ.image segment
theorem segment_inj:Function.Injective segment:=by
  intro e f h;apply links_inj;exact Prod.ext (position_inj (congrArg Prod.fst h)) (position_inj (congrArg Prod.snd h))
theorem clean:Clean segmentSet:=by
  constructor
  · rintro ⟨s,hs⟩;obtain ⟨e,_,rfl⟩:=mem_image.mp hs
    exact fun h=>(ordered_link e).ne (position_inj h)
  · rintro ⟨s,hs⟩ ⟨p,hp⟩
    obtain ⟨e,_,rfl⟩:=mem_image.mp hs
    obtain ⟨t,ht,hp⟩:=mem_biUnion.mp hp
    obtain ⟨f,_,rfl⟩:=mem_image.mp (mem_filter.mp ht).1
    rcases mem_insert.mp hp with rfl|hp
    · exact no_inner (ordered_link e).ne _
    · obtain rfl:=mem_singleton.mp hp;exact no_inner (ordered_link e).ne _
  · rintro ⟨s,hs⟩ ⟨t,ht⟩
    obtain ⟨e,_,rfl⟩:=mem_image.mp hs;obtain ⟨f,_,rfl⟩:=mem_image.mp ht
    intro h₁ h₂
    have ha:=position_inj h₁;have hb:=position_inj h₂
    exact ((ordered_link e).not_ge (by rw [ha,hb];exact (ordered_link f).le)).elim
theorem haar_set:MeasurePreserving segmentSet.restrict law (graphHaar segmentSet):=
  embedded_graph_haar _ clean
#print axioms no_inner
#print axioms clean
#print axioms haar_set
end
end LQG.Canonical.VarTetra.Parent.K5
