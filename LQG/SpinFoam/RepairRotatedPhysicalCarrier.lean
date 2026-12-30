import LQG.SpinFoam.RepairRelativeCartanCollision
import LQG.SpinFoam.FrameCartanMidpoint
import LQG.SpinFoam.MagneticBasisTransport

/-! Actual original arbitrary-frame CP¹ carrier, via the existing KAK
decomposition, exact coherent projection, and actual symmetric-power
SU₂ matrix action. This transfers the collision-safe trace norm from
Cartan coordinates to all original relative Lorentz frames. -/
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory LightlikePort Edge
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section

def rotatedCarrier (γ r : ℝ) (n : ℕ) (u v : SU2compact) :
    Matrix (MagIx n) (MagIx n) ℂ :=
  (D n v)ᴴ * boostMatrix γ r n * D n u⁻¹

def carrierPair {I : Type*} [Fintype I] (T : Matrix I I ℂ) (a b : I→ℂ) : ℂ :=
  star b ⬝ᵥ (T *ᵥ a)

lemma carrierPair_rotate {I : Type*} [Fintype I]
    (M U V : Matrix I I ℂ) (a b : I→ℂ) :
    carrierPair M (U*ᵥa) (V*ᵥb) = carrierPair (Vᴴ*M*U) a b := by
  unfold carrierPair
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

/-- Exact original CP¹ integral with the two rotations chosen by the
genuine relative Cartan decomposition. This is the uniform form of
the existing FrameCartanMidpoint.midpoint proof, with the same u,v,r
for every pair of coherent test vectors. -/
theorem uniform_midpoint_integral (X Y : Frame) (u v : SU2compact) (r : ℝ)
    (h : X⁻¹*Y=embed u*cartanFrame (2*r)*embed v)
    {ξ η : Spinor} (hx : sizeSq ξ=1) (hy : sizeSq η=1) (γ : ℝ) (n : ℕ) :
    (∫ z:ℂ,chartDensity γ n X Y ξ η z)=∫ z:ℂ,
      chartDensity γ n (cartanFrame (-r)) (cartanFrame r)
        (act u⁻¹.val ξ) (reverseRay (act v.val (antipode η))) z := by
  have left : (embed u*cartanFrame r)*(cartanFrame (-r)*embed u⁻¹)=1 := by
    rw [←mul_assoc,mul_assoc (embed u),cartan_add,add_neg_cancel,cartan_zero]; simp [embed]
  have right : (embed u*cartanFrame r)*(cartanFrame r*embed v)=X⁻¹*Y := by
    rw [h,←mul_assoc,mul_assoc (embed u),cartan_add,←two_mul]
  rw [coherent_face_relative _ _ _ _ _ _ hx hy,←left,←right,
    coherent_face_left_gauge _ _ _ _ _ _ _ hx hy]
  simp_rw [absorb_endpoints]

/-- Actual finite matrix reproduces every unit coherent projection of
the original full relative-frame integral. -/
theorem rotated_carrier_generates (γ : ℝ) (n : ℕ) (X Y : Frame)
    (u v : SU2compact) (r : ℝ)
    (h : X⁻¹*Y=embed u*cartanFrame (2*r)*embed v)
    {ξ η : Spinor} (hx : sizeSq ξ=1) (hy : sizeSq η=1) :
    ((n:ℂ)+1)*(∫ z:ℂ,chartDensity γ n X Y ξ η z) =
      (Real.pi:ℂ)*carrierPair (rotatedCarrier γ r n u v)
        (coherentColumn n ξ) (coherentColumn n (antipode η)) := by
  rw [uniform_midpoint_integral X Y u v r h hx hy γ n,matrix_generates,dual_inv]
  have hA := column_rotates n u⁻¹ (lift ξ hx)
  rw [ray_lift] at hA
  have hb : sizeSq (antipode η)=1 := (sizeSq_antipode _).trans hy
  have hB := column_rotates n v (lift (antipode η) hb)
  rw [ray_lift] at hB
  rw [hA,hB]
  change _ = (Real.pi:ℂ)*carrierPair _ _ _
  have e := carrierPair_rotate (boostMatrix γ r n) (D n u⁻¹) (D n v)
    (coherentColumn n ξ) (coherentColumn n (antipode η))
  exact congrArg ((Real.pi:ℂ)*·) e

lemma rotated_carrier_HS (γ r : ℝ) (n : ℕ) (u v : SU2compact) :
    hsNorm (rotatedCarrier γ r n u v)=magneticHS γ r n := by
  unfold rotatedCarrier
  have hu : ((D n v)ᴴ)ᴴ*(D n v)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep n v).property
  have hv : D n u⁻¹*(D n u⁻¹)ᴴ=1 :=
    Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep n u⁻¹).property
  rw [hsNorm_rotate _ _ _ hu hv, show boostMatrix γ r n=magneticMatrix γ r n from rfl,
    magneticMatrix_HS]

lemma rotated_carrier_envelope (γ : ℝ) (n : ℕ) (X Y : Frame)
    (u v : SU2compact) (r : ℝ)
    (h : X⁻¹*Y=embed u*cartanFrame (2*r)*embed v) :
    ENNReal.ofReal (hsNorm (rotatedCarrier γ r n u v)) ≤
      ENNReal.ofReal (32*(1+Real.cosh 1))*collisionENN (X⁻¹*Y) := by
  rw [rotated_carrier_HS]
  have hc : coshDist (X⁻¹*Y)=Real.cosh (2*r) := by rw [h,←cartan_bridge,coshDist_cartan]
  have hC : 0<(32*(1+Real.cosh 1):ℝ) := by positivity
  by_cases hz:r=0
  · have hc' : coshDist (X⁻¹*Y)=1 := by rw [hc,hz,mul_zero,Real.cosh_zero]
    rw [collisionENN,if_pos hc',ENNReal.mul_top]
    · exact le_top
    · exact ENNReal.ofReal_ne_zero_iff.mpr hC
  · have hc' : coshDist (X⁻¹*Y)≠1 := by
      rw [hc]
      exact (Real.one_lt_cosh.mpr (mul_ne_zero two_ne_zero hz)).ne'
    rw [collisionENN,if_neg hc',sphericalCollision,hc,
      show Real.cosh (2*r)=Real.cosh |2*r| from (Real.cosh_abs _).symm,
      Real.arcosh_cosh (abs_nonneg _)]
    have hR : 0 < |2*r| := abs_pos.mpr (mul_ne_zero two_ne_zero hz)
    simp only [sphericalBound,Real.arcosh_cosh (abs_nonneg _),if_neg hR.ne']
    rw [←ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    unfold collisionFactor
    by_cases hr:0<r
    · rw [abs_of_pos (by positivity : 0<2*r)]
      simpa [phiRadial,mul_assoc] using actual_HS_spherical_envelope γ hr n
    · have hr' : 0< -r := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hr) hz)
      have H : magneticHS γ r n=magneticHS (-γ) (-r) n := by
        simpa using magneticHS_neg γ (-r) n
      rw [H,abs_of_neg (by linarith : 2*r<0),show -(2*r)=2*(-r) by ring]
      simpa [phiRadial,mul_assoc] using actual_HS_spherical_envelope (-γ) hr' n

#print axioms rotated_carrier_generates
#print axioms rotated_carrier_envelope
end
end LQG.SpinFoam.Magnetic
