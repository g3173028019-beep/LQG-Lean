import LQG.Canonical.FiniteGauge

/-! All three regulated terms share the *same* base vertex after transforming
arbitrary endpoint frames. The finite scalar, not just its continuum limit,
is invariant. The spatial frame is held fixed in phase-space variations. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph
noncomputable section
variable {Γ e K Γ' e' K' : Form1} {κ γ : ℝ} {x : V3}

structure FramesMatch (C : LorentzCell Γ e K κ γ x) (D : LorentzCell Γ' e' K' κ γ x) (G : V3→SU2) : Prop where
  hor : ∀ a b p, (D.face a b).h p = G (patch x a b (0,p.2))*(C.face a b).h p*(G (patch x a b p))⁻¹
  vert : ∀ a b p, (D.face a b).v p = G (patch x a b (p.1,0))*(C.face a b).v p*(G (patch x a b p))⁻¹
  vol : ∀ a p, (D.edge a).edge p = G x*(C.edge a).edge p*(G (coordLine x a p.1))⁻¹
  extr : ∀ a p, (D.outer a).edge p = G x*(C.outer a).edge p*(G (coordLine x a p.1))⁻¹

variable (C : LorentzCell Γ e K κ γ x) (D : LorentzCell Γ' e' K' κ γ x) (G : V3→SU2)
variable (F : FramesMatch C D G)
include F

theorem face_frame (a b : Coord) (p : Plane) :
    areaQuotient (mat (box (D.face a b))) p=adjM (G x) (areaQuotient (mat (box (C.face a b))) p) := by
  apply area_frame
  simpa [patch] using rectangle_frame (C.face a b) (D.face a b) (fun p=>G (patch x a b p))
    (F.hor a b) (F.vert a b) p

theorem actual_face_trace_invariant (a b c : Coord) (r : V3) :
    cellTrace D.toRegulatorCell a b c r=cellTrace C.toRegulatorCell a b c r := by
  have h:= response_frame (C.edge c) (D.edge c) (G x) (fun t=>G (coordLine x c t)) (F.vol c) (r c)
  unfold cellTrace
  rw [face_frame C D G F a b,h,←adj_smul,tracePair_frame]

theorem actual_K_trace_invariant (a b c : Coord) (r : V3) :
    Kterm D a b c r=Kterm C a b c r := by
  have h:= response_frame (C.edge c) (D.edge c) (G x) (fun t=>G (coordLine x c t)) (F.vol c) (r c)
  have k (i : Coord) := response_frame (C.outer i) (D.outer i) (G x)
    (fun t=>G (coordLine x i t)) (F.extr i) (r i)
  unfold Kterm mCom
  rw [h,k a,k b,←adj_smul,←adj_smul,←adj_smul,←adj_mul,←adj_mul,←adj_sub,tracePair_frame]

theorem full_regulator_frame (r : V3) : fullRegulator D r=fullRegulator C r := by
  simp only [fullRegulator,cellEuclid,actual_face_trace_invariant C D G F,actual_K_trace_invariant C D G F]

#print axioms full_regulator_frame
end
end LQG.Canonical.Plaquette
