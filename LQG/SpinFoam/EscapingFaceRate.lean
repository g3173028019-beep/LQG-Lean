import LQG.SpinFoam.OrbitAveragingBound
import LQG.SpinFoam.TwoEndOrbitalAverage

/-! Quantitative noncompact suppression for **any one** escaping doubled
spin of the gauge-fixed four-simplex. Every other spin, every boundary ray,
and γ are arbitrary. No stationary-geometry hypothesis is required. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Laplace Edge LightlikePort
open MeasureTheory Filter Finset
noncomputable section

def turnFace (e:Face)(g:rotations)(a:Tet):SU2:=if a=e.1.1 then g.1 else if a=e.1.2 then g.2 else 1

theorem turnFace_cont (e:Face)(a:Tet):Continuous (fun g=>turnFace e g a):=by
  unfold turnFace;split_ifs <;> first | exact continuous_fst | exact continuous_snd | exact continuous_const

theorem own_source (e:Face)(g:rotations):turnFace e g e.1.1=g.1:=by simp [turnFace]
theorem own_sink (e:Face)(g:rotations):turnFace e g e.1.2=g.2:=by simp [turnFace,e.2.ne']

theorem one_face_rate (γ:ℝ)(D:Boundary)(e:Face):
  mass γ D ≤ 16^9*magneticFactor (D.twoSpin e)*radialVolume:=by
  have T:((univ:Finset Face) \ {e}).card=9:=by rw [card_sdiff_of_subset (subset_univ _),card_singleton,card_univ,face_count]
  have H:=averaged_mass rotationMeasure γ D (turnFace e) (turnFace_cont e) {e} (magneticFactor (D.twoSpin e))
  rw [←T];apply H;intro G
  simp only [selected,prod_singleton,recenter_face,own_source,own_sink]
  exact orbital_face_bound γ (D.twoSpin e) _ _ (D.source_norm e) (D.sink_norm e)

theorem radialVolume_nonneg : 0≤radialVolume:=integral_nonneg fun G=>prod_nonneg (fun f _=>(edgeRadial_positive G f).le)

theorem full_unweighted_inverse_spin (γ:ℝ)(D:Boundary)(e:Face):
   mass γ D ≤ (16^9*4*radialVolume)/((D.twoSpin e:ℝ)+1):=by
  apply (one_face_rate γ D e).trans
  have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_bound (D.twoSpin e)) (show (0:ℝ)≤16^9 by positivity)) radialVolume_nonneg
  exact h.trans_eq (by ring)

#print axioms one_face_rate
#print axioms full_unweighted_inverse_spin
end
end LQG.SpinFoam.Magnetic
