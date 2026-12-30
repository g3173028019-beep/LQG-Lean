import LQG.Continuum.BoostRotated
import LQG.SpinFoam.MagneticBasisTransport
import LQG.SpinFoam.FixedFrameSelection
import LQG.Kinematics.SpinGaugeNetwork
/-! Return the arbitrary-frame matrix used by the face Hessian to the
original noncompact CP¹ EPRL chart. For every pair of physical coherent
rays the matrix pairing equals the original Lorentz-frame integral;
the independently proved Symⁿ coherent-column covariance fixes its basis. -/
noncomputable section
open Matrix Complex MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.BoostJet
open LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort LQG.SpinFoam.Edge LQG.SpinFoam.Laplace
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
theorem inserted_cartan (S:Insertion) {n:ℕ} (hn:0<n) (hs:S.boost=true) (g r:ℝ):
    (S.matrixPath hn g).val r=S.U n*boostMatrix (rhoHan g n/n) (S.x*r/2) n*(S.U n)ᴴ:=by
  simp only [Insertion.matrixPath,MP.rotate,MP.diag,Insertion.single,hs,↓reduceIte,Path.scaled,corner,transfer,boostMatrix]
theorem rotated_pair {n:ℕ} (W B:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (x y:Fin (n+1)→ℂ):
    star (Wᴴ*ᵥy) ⬝ᵥ (B*ᵥ(Wᴴ*ᵥx))=star y ⬝ᵥ ((W*B*Wᴴ)*ᵥ x):=by
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,←Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
theorem original_chart (S:Insertion) {n:ℕ} (hn:0<n) (hs:S.boost=true) (g r:ℝ) (a b:SU2)
    (X Y:Frame) (h:X⁻¹*Y=embed S.q*cartanFrame (S.x*r)*embed S.q⁻¹):
    ((n:ℂ)+1)*(∫z:ℂ,chartDensity (rhoHan g n/n) n X Y (ray a) (reverseRay (ray b)) z)=
    (Real.pi:ℂ)*(star (coherentColumn n (ray b)) ⬝ᵥ ((S.matrixPath hn g).val r*ᵥcoherentColumn n (ray a))):=by
  have h':X⁻¹*Y=embed S.q*cartanFrame (2*(S.x*r/2))*embed S.q⁻¹:=by rw [show 2*(S.x*r/2)=S.x*r by ring];exact h
  rw [midpoint_integral_exact X Y S.q S.q⁻¹ (S.x*r/2) h' (ray_unit a) (reverse_is_unit (ray_unit b)),
    matrix_generates,dual_inv,dual_inv,column_rotates,column_rotates,Dinv,inserted_cartan S hn hs]
  congr 1
  change star ((S.U n)ᴴ*ᵥcoherentColumn n (ray b)) ⬝ᵥ _=_
  exact rotated_pair _ _ _ _
#print axioms original_chart
end LQG.Continuum.BoostJet
