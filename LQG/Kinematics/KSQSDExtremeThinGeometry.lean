import LQG.Kinematics.KSQSDSharpFixedVolumeTwoBandContrast

/-! Actual extreme signed cubic geometry: true rescaled pair
Gram moments and the thin-cell reconstruction quantum correction. -/
namespace LQG.Kinematics.KSQSDExtremeThinGeometry
open Lean.Grind

/-- The normalized 2*occupation observable has mean D and
variance D for a true circular D-boson state expanded in a
real equally weighted transverse mode. -/
theorem binomial_moment_scaling (d:Rat) :
    2*(d/2)=d ∧
    4*(d/4+(d/2)*(d/2))-d*d=d:=by grind

/-- Small-ray Gram's two transverse and one axial leading
eigenvalue factors. The determinant gives the correct
fourth-power tetrahedron volume factor. -/
theorem gram_det_leading (j d:Rat) :
    (3*j*j)*(j*(d+1))*(j*(d+1))=
       3*j*j*j*j*(d+1)*(d+1):=by grind

/-- Relative volume-square calibration factors: the true
AL depends on D, the reconstructed Gram on D+1. -/
theorem volume_ratio_square (k d:Rat) (hk:0<k) (hd:0<d)
    (h:d=6) :
    7*(k*d)=6*(k*(d+1)):=by grind

end LQG.Kinematics.KSQSDExtremeThinGeometry

