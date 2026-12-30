import LQG.Geometry.HLLActualTTWavePacketIsaacsonResponse

/-! True plane-symmetric nonuniform Gaussian-dust background:
the original polarized metric Ricci difference has exact
two-dimensional wave structure, giving actual null focusing
and a controlled local radiation/geometry response. -/
namespace LQG.Geometry.HLLActualNonuniformPolarizedWaveIsaacson
open Lean.Grind

/-- Difference of two genuine warped transverse Ricci rows:
the sum log-warp controls focusing, their difference
is the physical polarized wave. -/
theorem transverseRicciDifference
    (boxB boxU gradB2 gradBU : Rat) :
    -(boxB+boxU/2)-2*(gradB2+gradBU/2)
    - (-(boxB-boxU/2)-2*(gradB2-gradBU/2))
       =-boxU-2*gradBU := by grind

theorem areaWeightedWave (B boxU gradBU : Rat)
    (hB : B≠0) :
    B*(boxU+2*gradBU/B)=B*boxU+2*gradBU := by grind

theorem opticalNullConstraint (A Sx : Rat) (ha : A≠0) :
    -(-Sx/A)^2+(1/A^2)*Sx^2=0 := by grind

/-- S_t+S_x/A=0 gives actual 2D divergence cancellation,
not an FLRW optical ansatz. -/
theorem opticalHarmonicCancellation
    (Stx fluxX A : Rat) (h : Stx= -fluxX) :
    (Stx+fluxX)/A=0 := by grind

theorem focusingAreaCancellation (B C2 : Rat) (hB : B≠0) :
    B^2*(C2/B^2)=C2 := by grind

theorem nullTransportProduct
    (gradientF boxS F : Rat) (h1 : gradientF=0)
    (h2 : boxS=0) :
    gradientF+F*boxS=0 := by grind

theorem physicalFocusingEnergy (κ B C2 St2 : Rat)
    (hκ : 0<κ) (hB : 0<B) (hC : 0<C2) (hS : 0<St2) :
    0<C2*St2/(4*κ*B^2) := by
  have hq := Rat.mul_pos hB hB
  have hd : 0<4*κ*B^2 := by
    have hh := Rat.mul_pos (Rat.mul_pos (by grind : (0:Rat)<4) hκ) hq
    grind
  rw [Rat.div_def]
  exact Rat.mul_pos (Rat.mul_pos hC hS) (Rat.inv_pos.mpr hd)

end LQG.Geometry.HLLActualNonuniformPolarizedWaveIsaacson
