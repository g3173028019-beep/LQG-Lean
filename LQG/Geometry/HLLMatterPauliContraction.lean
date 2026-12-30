import LQG.Canonical.HLLGaugeMatrixAlgebra

/-! The original material coframe-vector contraction is the bilinear
Pauli trace identity, not the vector-square Gram used in M_minus. The
order of the two noncommutative operator factors is retained. -/
namespace LQG.Geometry.HLLMatterPauliContraction
open Matrix
open scoped Matrix BigOperators
open LQG.Canonical.HLLGaugeMatrixAlgebra
noncomputable section
variable (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

private theorem pair_smul_minusI (X Y : A) :
    ((-Complex.I) • X)*((-Complex.I) • Y)=-(X*Y) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have hI : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by linear_combination Complex.I_sq
  rw [hI,neg_smul,one_smul]

theorem vector_pair_identity (X Y : M2 A) :
    (∑ a : Fin 3, vectorTrace A a X * vectorTrace A a Y) =
      (-2 : A) * trace (X*Y) + trace X * trace Y := by
  rw [Fin.sum_univ_three,vectorTrace_zero,vectorTrace_zero,vectorTrace_one,vectorTrace_one,
    vectorTrace_two,vectorTrace_two,pair_smul_minusI,pair_smul_minusI]
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  noncomm_ring


theorem vector_pair_covariance (g : C2) (hg : star g*g=1) (X Y : M2 A) :
    (∑ a : Fin 3, vectorTrace A a (gaugeM A g X)*vectorTrace A a (gaugeM A g Y)) =
      ∑ a : Fin 3, vectorTrace A a X*vectorTrace A a Y := by
  rw [vector_pair_identity,vector_pair_identity,←gauge_mul A g hg,
    trace_gauge A g hg,trace_gauge A g hg,trace_gauge A g hg]

#print axioms vector_pair_identity
#print axioms vector_pair_covariance
end
end LQG.Geometry.HLLMatterPauliContraction
