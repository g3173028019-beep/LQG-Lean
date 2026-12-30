import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorBalancedCoarseGeometry

/-! Actual zero-mode canonical phase coordinates and Gram/covariance
normalization algebra. Analytic source derivatives and coarse TT readout
limits are proved in the companion note. -/
section Ring
variable {R : Type} [CommRing R]

def W (a b c d : R) := a*d-b*c

theorem true_phase_expansion
    (dh dp ch cp h p : R)
    (hW:W dh dp ch cp=1) :
    (W h p ch cp)*dh+(W dh dp h p)*ch=h ∧
    (W h p ch cp)*dp+(W dh dp h p)*cp=p := by
  simp [W] at *; constructor <;> grind

theorem actual_gram_determinant
    (u v b c : R) :
    (u^2+v^2)*(b^2+c^2)-(u*b+v*c)^2=(u*c-v*b)^2 := by grind

theorem proportional_zero_wronskian
    (d v x y p q r : R) :
    W (r*d) (r*v) x y + W p q d v =
      r*W d v x y-W d v p q := by
  simp [W]; grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem true_resonant_scaled_pure
    (A B C b bi : R)
    (hi:b*bi=1) (hg:A*C-B^2=b^2) :
    4*((A*bi/2)*(C*bi/2)-(B*bi/2)^2)=1 := by grind

theorem actual_coarse_determinant_excess
    (A B C b bi M : R) (hi:b*bi=1) (hg:A*C-B^2=b^2) :
    4*((A*bi/2)*(C*M*bi/2)-(B*bi/2)^2)-1=
     A*C*(M-1)*bi^2 := by grind

theorem canonical_weight_preservation
    (l x y z : R) (h:l*x*y=z) (hz:z=1) :
    l*x*y=1 := by grind

end Field

section Scaling
-- Twice the canonical rescaling exponents are used to avoid half powers.
theorem resonant_average_X_power : (-3+2:Int)= -1 := by decide
theorem resonant_average_Y_power : (-3-2:Int)= -5 := by decide
theorem resonant_cross_power : (-3+0:Int)= -3 := by decide
theorem coarse_canonical_commutator_power : (1+5-6:Int)=0 := by decide
theorem generic_coarse_commutator_power : (3+3-6:Int)=0 := by decide
end Scaling

#print axioms true_phase_expansion
#print axioms actual_gram_determinant
#print axioms actual_coarse_determinant_excess
end LQG.Phenomenology.HybridMassiveTensorBalancedCoarseGeometry
