import LQG.SpinFoam.RepairPhysicalTagRows
import LQG.SpinFoam.RepairActualPrincipalCompression
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 280000

/-- Actual full source tag row in the original outgoing-dual magnetic
convention: all normalized invariant tags are represented by the exact
Haar Parseval columns and the outgoing carrier is the true principal
compression. This is an actual vector array, not a generic PSD test. -/
def physicalSourceTagArray(a b c d:ℕ)(v:Fin (a+1)→ℂ)
    (T:Matrix (Fin (b+1)) (Fin (b+1)) ℂ):
      Matrix (TwoIx c d×Ix (fourSpins a b c d)) (Fin (b+1)) ℂ:=
  twoTagRow a b c d*sourceRowTest a b v T

theorem physical_source_tag_energy(a b c d:ℕ)(v:Fin (a+1)→ℂ)
    (T:Matrix (Fin (b+1)) (Fin (b+1)) ℂ):
    Magnetic.hsNorm (physicalSourceTagArray a b c d v T)^2=
      ((sourceRowTest a b v T)ᴴ*twoMarginal a b c d*sourceRowTest a b v T).trace.re:=by
  rw [Magnetic.hsNorm_trace]
  unfold physicalSourceTagArray
  rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (sourceRowTest a b v T)ᴴ,
    actual_middle_tag_gram]
  

theorem actual_source_tag_row_norm
    (γ ρ:ℝ)(hρ:0<ρ)(a c d:ℕ)(bin:Finset ℕ)(v:Fin (a+1)→ℂ)
    (U V:LightlikePort.SU2compact)(X Y:Frame)
    (h:X⁻¹*Y=embed U*cartanFrame (2*ρ)*embed V):
    (∑b∈actualSourceColors a c d bin,
      Magnetic.hsNorm (physicalSourceTagArray a b c d v
         (Magnetic.actualPrincipalCompression b γ X Y))^2)
      ≤ inputSq a v*(2*(1+Real.log ((a+c+d+1:ℕ):ℝ))*(sourceSphericalWeight ρ)^2):=by
  simp_rw [Magnetic.actual_principal_compression _ γ X Y U V ρ h,physical_source_tag_energy]
  exact actual_source_angular_HS_row γ ρ hρ a c d bin v U V

#print axioms actual_source_tag_row_norm
end
end LQG.SpinFoam.Edge
