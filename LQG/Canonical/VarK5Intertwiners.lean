import LQG.Canonical.VarK5Graph
import LQG.Canonical.VarHalfSpinWitness

/-! Actual nonzero intertwiners at all five vertices after handling
incoming complex conjugates by the unitary SU₂ duality intertwiner.
The four high-spin spectators need not be selected by enumerating their
magnetic tensor products. -/
namespace LQG.Canonical.VarTetra.Parent.K5
noncomputable section
open Matrix Finset LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry
open LQG.Geometry.OrientedVertex LQG.Geometry.VertexGaugeFlow
open LQG.SpinFoam.Edge LQG.Kinematics.Graph.Spin
def reorder (v:P) (w:Ix (localColors v)→ℂ) (b:LocalBasis Γ spin v):ℂ:=w ((internal v).symm b)
theorem equiv_entry (v:P) (g:Lightlike.SU2) (a b:LocalBasis Γ spin v):
    LQG.Geometry.VertexGaugeFlow.net (labels Γ spin v) g a b=
     action (localColors v) g ((internal v).symm a) ((internal v).symm b):=by
  change (∏i,Lightlike.SU2.spinMat (labels Γ spin v i) g.val (a i) (b i))=_
  rw [←(ordering v).prod_comp]
  rfl
theorem reorder_action (v:P) (g:Lightlike.SU2) (w:Ix (localColors v)→ℂ):
    LQG.Geometry.VertexGaugeFlow.net (labels Γ spin v) g*ᵥreorder v w=
    reorder v (action (localColors v) g*ᵥw):=by
  funext a
  change ∑b,LQG.Geometry.VertexGaugeFlow.net (labels Γ spin v) g a b*reorder v w b=_
  simp only [equiv_entry,reorder]
  exact (internal v).symm.sum_comp (fun i=>action (localColors v) g ((internal v).symm a) i*w i)
def dress (v:P) (w:Ix (localColors v)→ℂ) : LocalBasis Γ spin v→ℂ:=
  (bridge (labels Γ spin v) (incoming Γ v))ᴴ*ᵥreorder v w
theorem undress (v:P) (w:Ix (localColors v)→ℂ):
    bridge (labels Γ spin v) (incoming Γ v)*ᵥdress v w=reorder v w:=by
  rw [dress,mulVec_mulVec,bridge_right,one_mulVec]
theorem dress_fixed (v:P) {w:Ix (localColors v)→ℂ} (hw:w∈intertwinerSpace (localColors v)):
    EndFixed (labels Γ spin v) (incoming Γ v) (dress v w):=by
  apply (fixed_iff _ _ _).2;intro g
  rw [undress,reorder_action,hw g]
theorem survives (v:P) {w:Ix (localColors v)→ℂ} (hw:w≠0):dress v w≠0:=by
  intro hz;have H:=undress v w;rw [hz,mulVec_zero] at H
  apply hw;funext i
  simpa [reorder] using congrFun H.symm (internal v i)
abbrev LocalSeed (v:P):=intertwinerSpace (localColors v)
theorem inhabited_seed (v:P):∃p:LocalSeed v,p.val≠0:=by
  haveI : Nontrivial (LocalSeed v):=Module.finrank_pos_iff.mp (positive_rank v)
  obtain ⟨a,h⟩:=exists_ne (0:LocalSeed v)
  exact ⟨a,fun e=>h (Subtype.ext e)⟩
def seeds (central:LocalSeed 0) (v:P):LocalSeed v:=
  Function.update (fun t=>(inhabited_seed t).choose) 0 central v
theorem at_zero (central:LocalSeed 0):seeds central 0=central:=by simp [seeds]
theorem all_nonzero {central:LocalSeed 0} (hc:central.val≠0) (v:P):(seeds central v).val≠0:=by
  by_cases h:v=0
  · subst v;simpa [at_zero] using hc
  · simpa [seeds,Function.update_of_ne h] using (inhabited_seed v).choose_spec
#print axioms reorder_action
#print axioms dress_fixed
#print axioms all_nonzero
end
end LQG.Canonical.VarTetra.Parent.K5
