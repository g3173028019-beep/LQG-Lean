import LQG.SpinFoam.MelonAllCoherentFlags
import LQG.SpinFoam.MelonPhysicalMoment
/-! Original finite-boundary, finite-internal-spin melon: after all
coherent resolution measures are integrated out, each genuine bulk face
has three (not five) powers of d=2j+1 before the remaining CP¹ and Haar
integrals. The apparent higher pole of the unintegrated flag kernel
therefore does not give the ultraviolet divergence degree. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
abbrev V:Measure XY:=baseMeasure.prod baseMeasure
def reducedPre(γ:ℝ)(b:External→ℕ)(ca cb:ℕ):ℂ:=conj (signPhase γ ca)*signPhase γ cb*(extDims b:ℂ)^2
def reducedBase(γ:ℝ)(b:External→ℕ)(A B:Boundary)(x:XY):ℂ:=↑(mass x.1*mass x.2)*∏e:External,openReturn γ A B x e^b e
lemma reduced_moment(γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    pairTerm γ b A B ca cb n=∫x:XY,reducedPre γ b ca cb*reducedBase γ b A B x*∏i:Internal,((n i:ℂ)+1)^3*returnPhase γ x i^n i ∂V:=by
  have fix(x:XY):(sewWeight n b:ℂ)*(∫u:Rays,barePair γ n b A B (u,x) ∂U)=reducedVec γ n b A B x:=eliminate_flags .. 
  have I:(sewWeight n b:ℂ)*(∫t,barePair γ n b A B t ∂μ)=∫x:XY,reducedVec γ n b A B x ∂V:=by
    rw [integral_prod_symm _ (pair_L1 γ n b A B),←integral_const_mul];exact integral_congr_ae (ae_of_all _ fix)
  have scalar:(faceWeight n:ℂ)*(spinDims n b:ℂ)^2=(extDims b:ℂ)^2*∏i:Internal,((n i:ℂ)+1)^3:=by
    rw [dims_split,faceWeight];push_cast
    simp only [dim,ofReal_add,ofReal_natCast,ofReal_one,prod_pow];ring
  have algebra(x:XY):
      (reducedPre γ b ca cb*reducedBase γ b A B x*∏i:Internal,((n i:ℂ)+1)^3*returnPhase γ x i^n i)=
      (conj (signPhase γ ca)*signPhase γ cb*(faceWeight n:ℂ)*(spinDims n b:ℂ)^2)*reducedVec γ n b A B x:=by
    rw [show conj (signPhase γ ca)*signPhase γ cb*(faceWeight n:ℂ)*(spinDims n b:ℂ)^2=
         (conj (signPhase γ ca)*signPhase γ cb)*((faceWeight n:ℂ)*(spinDims n b:ℂ)^2) by ring,scalar]
    unfold reducedPre reducedBase reducedVec;rw [prod_mul_distrib];ring
  rw [public_pair];simp_rw [algebra];rw [integral_const_mul,←I];push_cast;ring
#print axioms reduced_moment
end
end LQG.SpinFoam.Melon
