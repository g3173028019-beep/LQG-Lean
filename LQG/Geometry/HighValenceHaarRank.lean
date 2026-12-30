import LQG.Geometry.VertexGaugeGeometry
import LQG.SpinFoam.EdgeCharacterFusion
import Mathlib.LinearAlgebra.Trace

namespace LQG.Geometry.HighValenceHaarRank
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.OrientedVertex
open LQG.Geometry.VertexGaugeGeometry (endProjector projector_range projector_identity oriented_continuous EndFixed)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def fixedSpace (n:ι→ℕ) : Submodule ℂ (SpinBasis n→ℂ) where
  carrier := {v | ∀g:SU2,net n g*ᵥv=v}
  zero_mem' g := Matrix.mulVec_zero _
  add_mem' hu hv g := by rw [Matrix.mulVec_add,hu g,hv g]
  smul_mem' z v hv g := by rw [Matrix.mulVec_smul,hv g]

theorem false_outgoing (n:ι→ℕ) (g:SU2) : orientNet n (fun _=>false) g=net n g := by rfl

def allProjector (n:ι→ℕ) : Mat (SpinBasis n) := endProjector n (fun _=>false)

theorem fixed_projection (n:ι→ℕ) : LinearMap.IsProj (fixedSpace n) (allProjector n).mulVecLin := by
  constructor
  · intro v g
    have hv:=projector_range n (fun _=>false) v g
    rw [false_outgoing] at hv
    exact hv
  · intro v hv
    change allProjector n*ᵥv=v
    apply projector_identity n _ v
    intro g;rw [false_outgoing];exact hv g

theorem net_trace (n:ι→ℕ) (g:SU2) : (net n g).trace=∏i,character (n i) g := by
  change (∑p:SpinBasis n,∏i,D (n i) g (p i) (p i))=_
  rw [←Fintype.prod_sum (fun (i:ι) (p:Fin (n i+1))=>D (n i) g p p)]
  rfl

theorem high_valence_character_rank (n:ι→ℕ) :
    (Module.finrank ℂ (fixedSpace n):ℂ)=∫g:SU2,(∏i,character (n i) g) ∂H := by
  rw [←(fixed_projection n).trace,Matrix.trace_mulVecLin_eq]
  simp_rw [←net_trace]
  simp only [allProjector,endProjector,Matrix.trace,Matrix.diag_apply]
  simp_rw [false_outgoing]
  exact (integral_finsetSum (f:=fun p g=>net n g p p) univ (fun p _=>by
    have h:=oriented_continuous n (fun _=>false) p p
    simp_rw [false_outgoing] at h
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

#print axioms fixed_projection
#print axioms high_valence_character_rank
end
end LQG.Geometry.HighValenceHaarRank
