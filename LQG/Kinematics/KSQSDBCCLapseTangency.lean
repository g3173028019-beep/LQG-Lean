import LQG.Kinematics.KSQSDBCCSmoothLapseResidual

/-! The shared homogeneous scalar generates a real volume term in
the initial derivative of a fine-lapse residual. It cancels on
uniform relative expansion, not by setting H_N=0 at each vertex. -/
namespace LQG.Kinematics.KS.QSDBCCLapseTangency
open Lean.Grind
section
variable {A : Type} [Ring A]
/-- Exact sandwich identity before taking volume to its classical
value. Gravity words at disjoint old stars commute with each other. -/
theorem sandwiched_difference (W H N : A) (h : H*N=N*H) :
    (W*H*W)*(W*N*W)-(W*N*W)*(W*H*W)=
    W*((H*(W*W)-(W*W)*H)*N-(N*(W*W)-(W*W)*N)*H)*W := by
  calc
    _ = W*((H*(W*W)-(W*W)*H)*N-(N*(W*W)-(W*W)*N)*H +
          (W*W)*(H*N-N*H))*W := by grind
    _ = _ := by rw [h]; grind
/-- Keep the momentum wing on both sides of the actual Hermitian
volume current; its two orderings need not agree. -/
theorem polarised_volume (H J K : A) :
 (H*J+J*H)+(H*J+J*H)-(H*K+K*H)-(H*K+K*H)=
   H*(J+J-K-K)+(J+J-K-K)*H := by grind
end
section
variable {A : Type} [CommRing A]
theorem opposing_mixed_lapse (p vNm vMn jmn : A) :
    p*(jmn-vNm)+p*(-jmn+vMn)=p*(vMn-vNm) := by grind
theorem uniform_expansion (v m n t : A) :
    m*(v*n*t)-n*(v*m*t)=0 := by grind
theorem antisymmetric_residual (m n j xm xn : A) :
    m*(n*j+xn)-n*(m*j+xm)=m*xn-n*xm := by grind
end
end LQG.Kinematics.KS.QSDBCCLapseTangency

