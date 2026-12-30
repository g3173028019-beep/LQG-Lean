import LQG.SpinFoam.EscapingFaceRate

/-! Two disjoint growing triangle representations suppress a **single
physical Lorentzian simplex** uniformly by their product of inverse spin
dimensions. The four independent compact rotations are node variables of
that simplex, not ten independently chosen edge rotations. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Laplace Edge LightlikePort
open MeasureTheory Filter Finset
noncomputable section

def apart (e f:Face):Prop:=e.1.1≠f.1.1 ∧ e.1.1≠f.1.2 ∧ e.1.2≠f.1.1 ∧ e.1.2≠f.1.2
theorem apart_ne {e f:Face}(h:apart e f):e≠f:=fun H=>h.1 (congrArg (fun k:Face=>k.1.1) H)

def turnBoth (e f:Face)(p:rotations×rotations)(a:Tet):SU2:=
  if a=e.1.1 then p.1.1 else if a=e.1.2 then p.1.2 else turnFace f p.2 a

theorem turnBoth_cont (e f:Face)(a:Tet):Continuous (fun p=>turnBoth e f p a):=by
  unfold turnBoth;split_ifs
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact (turnFace_cont f a).comp continuous_snd

theorem two_face_rate (γ:ℝ)(D:Boundary){e f:Face}(h:apart e f):
  mass γ D ≤ 16^8*(magneticFactor (D.twoSpin e)*magneticFactor (D.twoSpin f))*radialVolume:=by
  let μ:=rotationMeasure.prod rotationMeasure
  have ne:=apart_ne h
  have T:((univ:Finset Face) \ {e,f}).card=8:=by
    rw [card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ,face_count]
  rw [←T]
  apply averaged_mass μ γ D (turnBoth e f) (turnBoth_cont e f)
  intro G
  let A(t:Face)(r:rotations):=‖physicalFace γ (D.twoSpin t) (fixLast G t.1.1*embed r.1) (fixLast G t.1.2*embed r.2) (D.source t) (D.sink t)‖
  have B(t:Face):(∫r,A t r ∂rotationMeasure) ≤ magneticFactor (D.twoSpin t)*edgeRadial G t:=
    orbital_face_bound γ (D.twoSpin t) _ _ (D.source_norm t) (D.sink_norm t)
  have atE(p:rotations×rotations):
    ‖propagator γ D (recenter (turnBoth e f p) G) e‖=A e p.1:=by
    simp only [recenter_face,turnBoth,ite_true,if_neg e.2.ne',A]
  have atF(p:rotations×rotations):
    ‖propagator γ D (recenter (turnBoth e f p) G) f‖=A f p.2:=by
    simp only [recenter_face,turnBoth,if_neg h.1.symm,if_neg h.2.2.1.symm,if_neg h.2.1.symm,if_neg h.2.2.2.symm,own_source,own_sink,A]
  simp only [selected,prod_pair ne,atE,atF]
  change (∫p:rotations×rotations,A e p.1 * A f p.2 ∂rotationMeasure.prod rotationMeasure) ≤ _
  rw [integral_prod_mul]
  apply (mul_le_mul (B e) (B f) (integral_nonneg (fun p=>norm_nonneg _)) (mul_nonneg (by unfold magneticFactor;positivity) (edgeRadial_positive G e).le)).trans_eq
  ring

theorem matched_inverse_dimensions (γ:ℝ)(D:Boundary){e f:Face}(h:apart e f):
  mass γ D ≤ (16^8*16*radialVolume)/(((D.twoSpin e:ℝ)+1)*((D.twoSpin f:ℝ)+1)):=by
  apply (two_face_rate γ D h).trans
  have B:=mul_le_mul (factor_bound (D.twoSpin e)) (factor_bound (D.twoSpin f)) (by unfold magneticFactor;positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B (show (0:ℝ)≤16^8 by positivity)) radialVolume_nonneg).trans_eq
  simp only [div_eq_mul_inv,mul_inv_rev];ring

#print axioms two_face_rate
#print axioms matched_inverse_dimensions
end
end LQG.SpinFoam.Magnetic
