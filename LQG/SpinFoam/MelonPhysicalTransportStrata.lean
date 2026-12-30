import LQG.SpinFoam.MelonSaturationAlgebra
import LQG.SpinFoam.MelonParabolicFace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Attach the independently checked field-generic trichotomy to the
actual conjugate-transpose action of the physical closed SL₂ frame
transport. The complex discriminant always has a square root. Thus
the rank-two, quartic-Jordan, and central saturation charts exhaust
the genuine relative-frame possibilities, including noncompact ones.
This is a pointwise geometric classification, not a statement of
measure or simultaneous spin-foam critical configurations. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def closedMatrix (H : Frame) : ClosedTransport.Mat ℂ :=
  ⟨conj (H.val 0 0),conj (H.val 1 0),conj (H.val 0 1),conj (H.val 1 1)⟩

lemma closed_matrix_det (H : Frame) : ClosedTransport.det (closedMatrix H)=1 := by
  have D := (Matrix.det_fin_two H.val).symm.trans H.property
  have E := congrArg (fun z:ℂ=>conj z) D
  simp only [map_sub,map_mul,map_one] at E
  unfold closedMatrix ClosedTransport.det
  dsimp
  linear_combination E

lemma closed_matrix_action (H : Frame) (z : Spinor) :
    ClosedTransport.applyMat (closedMatrix H) z=transport H z := rfl

lemma closed_matrix_scale (r : ℂ) (z : Spinor) :
    ClosedTransport.smul r z=scale r z := rfl

lemma closed_matrix_wedge (z w : Spinor) :
    ClosedTransport.wedge z w=areaDet z w := rfl

lemma closed_matrix_add (z w : Spinor) :
    ClosedTransport.vadd z w=spinAdd z w := rfl

theorem relative_transport_exhaustive (x : XY) (e : Internal) :
    ClosedTransport.Regular (closedMatrix (relativeFaceHolonomy x e)) ∨
      ClosedTransport.Parabolic (closedMatrix (relativeFaceHolonomy x e)) ∨
      ClosedTransport.Central (closedMatrix (relativeFaceHolonomy x e)) := by
  let M:=closedMatrix (relativeFaceHolonomy x e)
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (ClosedTransport.discriminant M) (by decide : 0<2)
  exact ClosedTransport.split_SL2_trichotomy M δ
    (closed_matrix_det _) (by norm_num) hδ

theorem relative_transport_strata_disjoint (x : XY) (e : Internal) :
    let M:=closedMatrix (relativeFaceHolonomy x e)
    (ClosedTransport.Regular M→¬ClosedTransport.Parabolic M ∧ ¬ClosedTransport.Central M) ∧
      (ClosedTransport.Parabolic M→¬ClosedTransport.Central M) :=
  ClosedTransport.trichotomy_disjoint _ (closed_matrix_det _)

/-- For an SL₂ frame with distinct eigenvalues, every actual saturated
spinor at vertex one is proportional to one of exactly two lines. -/
theorem physical_regular_lines (H : Frame) (h : ClosedTransport.Regular (closedMatrix H)) :
    ∃z0 z1:Spinor,areaDet z0 z1≠0 ∧ ∀z:Spinor,
      areaDet z (transport H z)=0 ↔
        (∃r:ℂ,z=scale r z0) ∨ (∃r:ℂ,z=scale r z1) := by
  obtain ⟨r,s,hrs,_,z0,z1,hzw,h0,h1⟩ := h
  exact ⟨z0,z1,hzw,fun z=>ClosedTransport.exactly_two_regular_lines _ _ _ z r s hzw hrs h0 h1⟩

theorem physical_parabolic_line (H : Frame) (h : ClosedTransport.Parabolic (closedMatrix H)) :
    ∃z0 z1:Spinor,areaDet z0 z1≠0 ∧ ∀z:Spinor,
      areaDet z (transport H z)=0 ↔ ∃r:ℂ,z=scale r z0 := by
  obtain ⟨r,_,z0,z1,hzw,h0,h1⟩ := h
  exact ⟨z0,z1,hzw,fun z=>ClosedTransport.exactly_one_parabolic_line _ _ _ z r hzw h0 h1⟩

theorem physical_central_lines (H : Frame) (h : ClosedTransport.Central (closedMatrix H)) :
    ∀z:Spinor,areaDet z (transport H z)=0 := by
  intro z
  change ClosedTransport.wedge z (ClosedTransport.applyMat (closedMatrix H) z)=0
  rcases h with h|h <;> rw [h] <;> exact ClosedTransport.every_central_line _ _

theorem saturated_spinor_eigenline (γ : ℝ) (x : XY) (e : Internal)
    (h : ‖returnPhase γ x e‖=1) :
    areaDet (chart (x.1.2 e)) (transport (relativeFaceHolonomy x e) (chart (x.1.2 e)))=0 := by
  obtain ⟨W⟩:=saturated_endpoint_match γ x e h
  rw [physical_loop_eigen W]
  unfold areaDet scale
  ring

theorem saturation_regular_two_line_obstruction (γ : ℝ) (x : XY) (e : Internal)
    (h : ClosedTransport.Regular (closedMatrix (relativeFaceHolonomy x e))) :
    ∃z0 z1:Spinor,areaDet z0 z1≠0 ∧
      (‖returnPhase γ x e‖=1 →
        (∃r:ℂ,chart (x.1.2 e)=scale r z0) ∨ (∃r:ℂ,chart (x.1.2 e)=scale r z1)) := by
  obtain ⟨z0,z1,hzw,H⟩:=physical_regular_lines _ h
  exact ⟨z0,z1,hzw,fun hsat=>(H _).mp (saturated_spinor_eigenline γ x e hsat)⟩

#print axioms relative_transport_exhaustive
#print axioms physical_regular_lines
#print axioms physical_parabolic_line
#print axioms saturation_regular_two_line_obstruction
end
end LQG.SpinFoam.Melon
