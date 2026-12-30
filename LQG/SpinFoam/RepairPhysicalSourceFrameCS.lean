import LQG.SpinFoam.RepairPhysicalSourceTagArray
import LQG.SpinFoam.RepairRadialTensorTest
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 350000

def magneticInput(a:ℕ)(γ:ℝ)(X:Frame)(f:L2C):Fin (a+1)→ℂ:=
  fun i=>⟪translatedMagnetic a γ X i,f⟫_ℂ

lemma magneticInput_energy(a:ℕ)(γ:ℝ)(X:Frame)(f:L2C):
    inputSq a (magneticInput a γ X f)=(⟪f,actualMagneticProjector a γ X f⟫_ℂ).re:=by
  rw [actualMagneticProjector_energy]
  rfl

abbrev SrcTag(a b c d:ℕ):=Ix (fourSpins a b c d)

def sourceProbeArray {I:Type*}[Fintype I](a b c d:ℕ)(γ:ℝ)(X:Frame)
    (F G:SrcTag a b c d→Fin (b+1)→I→L2C):
    Matrix (TwoIx c d×SrcTag a b c d) (Fin (b+1)) ℂ:=
  Matrix.of fun z y=>radialTensorTest c d γ X (F z.2 y) (G z.2 y) z.1.1 z.1.2

def sourceProbeEnergy {I:Type*}[Fintype I](a b c d:ℕ)(γ:ℝ)(X:Frame)
    (F:SrcTag a b c d→Fin (b+1)→I→L2C):ℝ :=
  ∑t:SrcTag a b c d,∑y:Fin (b+1),∑i:I,(⟪F t y i,actualMagneticProjector c γ X (F t y i)⟫_ℂ).re

theorem sourceProbeEnergy_bound {I:Type*}[Fintype I](a b c d:ℕ)(γ:ℝ)(X:Frame)
    (F G:SrcTag a b c d→Fin (b+1)→I→L2C)(hG:∀t y,Orthonormal ℂ (G t y)):
    hsNorm (sourceProbeArray a b c d γ X F G)^2≤sourceProbeEnergy a b c d γ X F:=by
  unfold hsNorm sourceProbeArray sourceProbeEnergy
  rw [Real.sq_sqrt (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _)]
  simp only [Matrix.of_apply,Fintype.sum_prod_type]
  -- Reorder the actual recorded output tag, outgoing magnetic label
  -- and two radial magnetic endpoints; no new independent color.
  calc
    _ = ∑t:SrcTag a b c d,∑y:Fin (b+1),∑i:MagIx c,∑j:MagIx d,
      ‖radialTensorTest c d γ X (F t y) (G t y) i j‖^2:=by
      calc
        _ = ∑p:MagIx c×MagIx d,∑z:SrcTag a b c d×Fin (b+1),
           ‖radialTensorTest c d γ X (F z.1 z.2) (G z.1 z.2) p.1 p.2‖^2:=by simp only [Fintype.sum_prod_type]
        _ = ∑z:SrcTag a b c d×Fin (b+1),∑p:MagIx c×MagIx d,
           ‖radialTensorTest c d γ X (F z.1 z.2) (G z.1 z.2) p.1 p.2‖^2:=sum_comm
        _ = _:=by simp only [Fintype.sum_prod_type]
    _≤_:=sum_le_sum fun t _=>sum_le_sum fun y _=>actual_radial_tensor_test_energy c d γ X (F t y) (G t y) (hG t y)

lemma hsPair_bound {I O:Type*}[Fintype I][Fintype O](A B:Matrix I O ℂ):
    ‖∑i:I,∑j:O,conj (B i j)*A i j‖≤hsNorm A*hsNorm B:=by
  rw [←Fintype.sum_prod_type (f:=fun z:I×O=>conj (B z.1 z.2)*A z.1 z.2)]
  calc
    _≤∑z:I×O,‖conj (B z.1 z.2)*A z.1 z.2‖:=norm_sum_le _ _
    _≤_:=by
      simp only [norm_mul,Complex.norm_conj]
      have h:=Real.sum_mul_le_sqrt_mul_sqrt (univ:Finset (I×O))
          (fun z=>‖A z.1 z.2‖) (fun z=>‖B z.1 z.2‖)
      simpa only [Fintype.sum_prod_type,hsNorm,mul_comm] using h

/-- True three-leg source matrix element with arbitrary finite
Schmidt tests on the two principal radial output carriers. -/
def sourceScalarAt {I:Type*}[Fintype I](a c d:ℕ)(γ:ℝ)(X B:Frame)(bin:Finset ℕ)(f:L2C)
    (F G:∀b:ℕ,SrcTag a b c d→Fin (b+1)→I→L2C):ℂ :=
    ∑b∈actualSourceColors a c d bin,∑z:TwoIx c d×SrcTag a b c d,∑y:Fin (b+1),
      conj (sourceProbeArray a b c d γ X (F b) (G b) z y)*
        physicalSourceTagArray a b c d (magneticInput a γ X f)
           (actualPrincipalCompression b γ X B) z y

def sourceFullProbeEnergy {I:Type*}[Fintype I](a c d:ℕ)(γ:ℝ)(X:Frame)(bin:Finset ℕ)
    (F:∀b:ℕ,SrcTag a b c d→Fin (b+1)→I→L2C):ℝ:=
  ∑b∈actualSourceColors a c d bin,sourceProbeEnergy a b c d γ X (F b)

/-- The original physical source row tested against actual principal
radial tensor probes obeys precisely the product weighted-frame
Cauchy majorant, before integrating its Lorentz normal. -/
theorem source_scalar_frame_bound {I:Type*}[Fintype I](a c d:ℕ)(γ ρ:ℝ)(hρ:0<ρ)
    (X B:Frame)(U V:SU2compact)(h:X⁻¹*B=embed U*cartanFrame (2*ρ)*embed V)
    (bin:Finset ℕ)(f:L2C)(F G:∀b:ℕ,SrcTag a b c d→Fin (b+1)→I→L2C)
    (hG:∀b t y,Orthonormal ℂ (G b t y)):
    ‖sourceScalarAt a c d γ X B bin f F G‖≤
      Real.sqrt (inputSq a (magneticInput a γ X f)*
        (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))*(sourceSphericalWeight ρ)^2))*
      Real.sqrt (sourceFullProbeEnergy a c d γ X bin F):=by
  let Ar(b:ℕ):Matrix (TwoIx c d×SrcTag a b c d) (Fin (b+1)) ℂ:=
    physicalSourceTagArray a b c d (magneticInput a γ X f) (actualPrincipalCompression b γ X B)
  let Pr(b:ℕ):Matrix (TwoIx c d×SrcTag a b c d) (Fin (b+1)) ℂ:=
    sourceProbeArray a b c d γ X (F b) (G b)
  have ha:=actual_source_tag_row_norm γ ρ hρ a c d bin (magneticInput a γ X f) U V X B h
  have hp:(∑b∈actualSourceColors a c d bin,hsNorm (Pr b)^2)≤sourceFullProbeEnergy a c d γ X bin F:=
    sum_le_sum fun b _=>sourceProbeEnergy_bound a b c d γ X (F b) (G b) (hG b)
  unfold sourceScalarAt
  calc
    _≤∑b∈actualSourceColors a c d bin,‖∑z:TwoIx c d×SrcTag a b c d,∑y:Fin (b+1),
      conj (Pr b z y)*Ar b z y‖:=norm_sum_le _ _
    _≤∑b∈actualSourceColors a c d bin,hsNorm (Ar b)*hsNorm (Pr b):=
      sum_le_sum fun b _=>hsPair_bound (Ar b) (Pr b)
    _≤Real.sqrt (∑b∈actualSourceColors a c d bin,hsNorm (Ar b)^2)*
       Real.sqrt (∑b∈actualSourceColors a c d bin,hsNorm (Pr b)^2):=Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _≤_:=mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

#print axioms sourceProbeEnergy_bound
#print axioms source_scalar_frame_bound
end
end LQG.SpinFoam.Edge
