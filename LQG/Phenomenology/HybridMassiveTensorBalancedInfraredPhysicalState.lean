import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorBalancedInfraredPhysicalState

/-! Exact 2x2 covariance and midpoint number algebra. Actual original
threshold vectors, state positivity and integrability are analytical. -/

section Ring
variable {R : Type} [CommRing R]

def det2 (a b d : R) := a*d-b^2

theorem covariance_sum_det
    (a b d A B D : R) :
    det2 (a+A) (b+B) (d+D)
    =det2 a b d+det2 A B D+(d*A+a*D-2*b*B) := by
  simp [det2]; grind

theorem zero_vectors_covariance_det
    (u v X Y : R) :
    det2 (u^2+X^2) (u*v+X*Y) (v^2+Y^2)=(u*Y-v*X)^2 := by
  simp [det2]; grind

theorem adjugate_sum_linear
    (a b d A B D : R) :
    d+D=d+D ∧ -(b+B)= -b-B ∧ a+A=a+A := by
  exact ⟨rfl,by grind,rfl⟩

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_distance_determinant
    (d1 d2 cross P beta2 : R)
    (h1:4*d1=1) (h2:4*d2=1)
    (hc:4*cross=2+4*beta2)
    (hp:P=d1+d2+cross) :
    P=1+beta2 := by grind

theorem normalized_midpoint_purity
    (P s si Vdet : R)
    (hs:s^2=P) (hi:s*si=1) (hv:Vdet=P*si^2/4) :
    4*Vdet=1 := by grind

theorem balanced_number_identity
    (C Ci beta2 tr n : R)
    (hc:C^2=1+beta2) (hi:C*Ci=1)
    (ht:tr=(4+4*beta2)*Ci/2) (hn:4*n=tr-2) :
    2*n=C-1 := by grind

theorem balanced_total_identity
    (C n1 n2 : R) (h1:2*n1=C-1) (h2:2*n2=C-1) :
    n1+n2=C-1 := by grind

theorem simultaneous_det_rescale
    (P Vdet scale : R)
    (hs:4*scale^2*P=1) (hd:Vdet=scale^2*P) :
    4*Vdet=1 := by grind

end Field

section Weight

theorem generic_covariance_power : (-3-(-3):Int)=0 := by decide
theorem resonant_covariance_power : (-3-(-1):Int)= -2 := by decide
theorem generic_particle_shell_power : (2-3:Int)= -1 := by decide
theorem generic_energy_shell_power : (3-3:Int)=0 := by decide
theorem resonant_particle_shell_power : (2-1:Int)=1 := by decide
theorem resonant_covariance_measure_power : (2-2:Int)=0 := by decide

end Weight

#print axioms covariance_sum_det
#print axioms zero_vectors_covariance_det
#print axioms balanced_number_identity
end LQG.Phenomenology.HybridMassiveTensorBalancedInfraredPhysicalState
