import LQG.SpinFoam.RepairPhysicalCoupledProjector
import LQG.SpinFoam.RepairRotatedPhysicalCarrier
import LQG.SpinFoam.RepairSourceColorHarmonic
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
set_option maxHeartbeats 300000

/-- Exact trace of the source partial trace tested against a physical
incoming spin vector and an outgoing transfer carrier. -/
def sourceRowTest (a b:ℕ)(v:Fin (a+1)→ℂ)
    (T:Matrix (Fin (b+1)) (Fin (b+1)) ℂ):
    Matrix (TwoIx a b) (Fin (b+1)) ℂ:=
  Matrix.of fun p y=>v p.1*star (T y p.2)

def inputSq (a:ℕ)(v:Fin (a+1)→ℂ):ℝ:=∑i,‖v i‖^2

lemma sourceRowTest_hs(a b:ℕ)(v:Fin (a+1)→ℂ)
    (T:Matrix (Fin (b+1)) (Fin (b+1)) ℂ):
    Magnetic.hsNorm (sourceRowTest a b v T)^2=inputSq a v*Magnetic.hsNorm T^2:=by
  unfold Magnetic.hsNorm inputSq
  rw [Real.sq_sqrt (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _)]
  simp only [sourceRowTest,Matrix.of_apply,Fintype.sum_prod_type,norm_mul,norm_star,mul_pow]
  calc
    _ = ∑i:Fin (a+1),‖v i‖^2*(∑j:Fin (b+1),∑y:Fin (b+1),‖T y j‖^2) := by simp only [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_mul, sum_comm (f:=fun j:Fin (b+1)=>fun y:Fin (b+1)=>‖T y j‖^2)]

theorem sourceRow_trace_bound (a b c d:ℕ)(v:Fin (a+1)→ℂ)
    (T:Matrix (Fin (b+1)) (Fin (b+1)) ℂ):
    ((sourceRowTest a b v T)ᴴ*twoMarginal a b c d*sourceRowTest a b v T).trace.re ≤
      inputSq a v * differenceWeight a b * Magnetic.hsNorm T^2:=by
  let U:=sourceRowTest a b v T
  have h:= (source_marginal_psd_bound a b c d).conjTranspose_mul_mul_same U
  have ht:=h.trace_nonneg
  have he:Uᴴ*(differenceWeight a b • (1:Matrix (TwoIx a b) (TwoIx a b) ℂ)-twoMarginal a b c d)*U=
      differenceWeight a b • (Uᴴ*U)-Uᴴ*twoMarginal a b c d*U:=by
    simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,Matrix.trace_sub,Matrix.trace_smul] at ht
  have hreal:= (RCLike.nonneg_iff.mp ht).1
  change 0≤(differenceWeight a b • (Uᴴ*U).trace-(Uᴴ*twoMarginal a b c d*U).trace).re at hreal
  simp only [Complex.sub_re] at hreal
  change 0≤(((differenceWeight a b:ℝ):ℂ)*(Uᴴ*U).trace).re-(Uᴴ*twoMarginal a b c d*U).trace.re at hreal
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hreal
  rw [←Magnetic.hsNorm_trace,sourceRowTest_hs] at hreal
  change (Uᴴ*twoMarginal a b c d*U).trace.re ≤ _
  linarith


lemma differenceWeight_sourceColorWeight (a b:ℕ):differenceWeight a b=sourceColorWeight a b:=by
  unfold differenceWeight sourceColorWeight sourceDimensionGap
  rw [show (max a b-min a b:ℕ)=(a+1-(b+1))+(b+1-(a+1)) by omega,one_div]

/-- Actual original row of the full outgoing-color and all normalized
tag sum, with the real compressed Lorentz transfer at arbitrary
relative compact frames. This is Eq.(3) of the Green-side argument. -/
theorem actual_source_angular_HS_row
    (γ ρ:ℝ)(hρ:0<ρ)(a c d:ℕ)(bin:Finset ℕ)(v:Fin (a+1)→ℂ)
    (U V:LightlikePort.SU2compact):
    (∑b∈actualSourceColors a c d bin,
      let B:=sourceRowTest a b v (Magnetic.rotatedCarrier γ ρ b U V)
      (Bᴴ*twoMarginal a b c d*B).trace.re)
       ≤ inputSq a v * (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))*(sourceSphericalWeight ρ)^2) := by
  have hv : 0 ≤ inputSq a v:=by unfold inputSq;positivity
  calc
    _ ≤ ∑b∈actualSourceColors a c d bin,
        inputSq a v*(sourceColorWeight a b*Magnetic.magneticHS γ ρ b^2) := by
      apply sum_le_sum
      intro b _
      have h:=sourceRow_trace_bound a b c d v (Magnetic.rotatedCarrier γ ρ b U V)
      rw [differenceWeight_sourceColorWeight,Magnetic.rotated_carrier_HS] at h
      simpa only [mul_assoc] using h
    _ = inputSq a v * (∑b∈actualSourceColors a c d bin,
      sourceColorWeight a b*Magnetic.magneticHS γ ρ b^2) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_source_color_HS_sum γ ρ hρ a c d bin) hv

#print axioms actual_source_angular_HS_row

#print axioms sourceRow_trace_bound
end
end LQG.SpinFoam.Edge
