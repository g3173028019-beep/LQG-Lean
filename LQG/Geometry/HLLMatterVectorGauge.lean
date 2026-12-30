import LQG.Geometry.HLLMatterAdjointCoefficients
import LQG.Canonical.HLLOriginalScalarGauge

/-! Actual original HLL vector primitive, not its square, transforms
with the same fundamental SU(2) coefficients as the centered source
coframe. Orthogonality is derived from the exact Pauli basis. -/
namespace LQG.Geometry.HLLMatterVectorGauge
open Matrix Finset
open scoped Matrix InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLActualEuclideanTrace LQG.Canonical.HLLActualVectorTrace LQG.Canonical.HLLActualWeightedClover
open LQG.Canonical.HLLActualEuclideanVectorGauge LQG.Canonical.HLLActualVertexVolumeGauge
open LQG.Canonical.HLLOriginalScalarGauge LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Geometry.HLLMatterAdjointCoefficients
noncomputable section
attribute [local instance] Classical.decEq

def Tau (a : Fin 3) : C2 := fun i j=>tau a i j

theorem tauHalf (a : Fin 3) : Tau a=(-2*Complex.I) • H a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Tau,tau,HLLMatterAdjointCoefficients.H,LQG.Kinematics.Graph.SpinDiff.half,Matrix.smul_apply,smul_eq_mul,Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem lowerTau (g : C2) (hg : g*star g=1) (a : Fin 3) :
    star g*Tau a*g=∑ b,coeff g a b • Tau b := by
  simp_rw [tauHalf,Matrix.mul_smul,Matrix.smul_mul]
  rw [lowerBasis g hg a,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact smul_comm (-2*Complex.I) (coeff g a b) _

theorem column_orth (g : C2) (hl : star g*g=1) (hr : g*star g=1)
    (b c : Fin 3) :
    (∑ a,coeff g a b*coeff g a c)=if b=c then 1 else 0 := by
  have h : star g*(g*H b*star g)*g=H b := by
    calc
      _ = (star g*g)*H b*(star g*g) := by noncomm_ring
      _ = _ := by rw [hl,Matrix.one_mul,Matrix.mul_one]
  rw [upperBasis g hl b,Finset.mul_sum,Finset.sum_mul] at h
  simp_rw [Matrix.mul_smul,Matrix.smul_mul,lowerBasis g hr] at h
  have he := congrArg (extract c) h
  simp only [map_sum,map_smul,extract_H,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq'] at he
  simpa [eq_comm] using he

section Algebra
variable (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
private theorem lift_smul' (z : ℂ) (X : C2) :
    lift A (z • X)=z • lift A X := by
  ext i j
  rw [lift_apply,Matrix.smul_apply,smul_eq_mul,map_mul,Matrix.smul_apply,lift_apply,Algebra.smul_def]

private theorem lift_sum' (X : Fin 3→C2) :
    lift A (∑ a,X a)=∑ a,lift A (X a) := by
  ext i j
  simp [lift,Matrix.sum_apply]

theorem vectorTraceTransform (g : C2) (hg : g*star g=1) (X : M2 A) (a : Fin 3) :
    vectorTrace A a (gaugeM A g X)=∑ b,coeff g a b • vectorTrace A b X := by
  change trace (lift A (Tau a)*gaugeM A g X)=∑ b,coeff g a b • trace (lift A (Tau b)*X)
  calc
    _ = trace ((lift A (Tau a)*lift A g*X)*lift A (star g)) := by
      rw [gaugeM,lift_star]
      exact congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
    _ = trace (lift A (star g)*(lift A (Tau a)*lift A g*X)) :=
      (trace_scalar_cycle A _ _).symm
    _ = trace (lift A (star g*Tau a*g)*X) := by
      simp only [lift_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [lowerTau g hg a,lift_sum',Finset.sum_mul,Matrix.trace_sum]
      simp only [lift_smul',Matrix.smul_mul,Matrix.trace_smul]

end Algebra

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

theorem originalVectorCovariant (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (g : V→SU2) (a : Fin 3) :
    gaugeAlg Γ g (ofWord (basis E) (vectorRaw Γ C T p v a))=
      ∑ b,coeff (g v).val a b • ofWord (basis E) (vectorRaw Γ C T p v b) := by
  simp_rw [vectorRaw,vector_formula]
  have hV : gaugeAlg Γ g (ofWord (basis E) (actualVolume Γ T p v)) =
      ofWord (basis E) (actualVolume Γ T p v) :=
    vertexVol_invariant Γ T (LQG.Canonical.HLLActualVolumeScale.alScale p.beta p.lp2) v g
  rw [map_smul,map_vectorTrace,X_covariance Γ g C v (actualVolume Γ T p v) hV]
  rw [vectorTraceTransform _ _ (specialUnitary_right (g v))]
  simp only [Finset.smul_sum,smul_smul,mul_comm]

#print axioms column_orth
#print axioms vectorTraceTransform
#print axioms originalVectorCovariant
end
end LQG.Geometry.HLLMatterVectorGauge
