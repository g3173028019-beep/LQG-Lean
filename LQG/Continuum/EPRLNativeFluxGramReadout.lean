import LQG.Continuum.EPRLNativeRestRows
import LQG.Continuum.EPRLNativeConormalScale
import LQG.SpinFoam.InvariantNormalArea

/-! Native physical covector wedge Gram and the exact rest-frame flux
meter. The same signed Lorentz conormals used in the original EPRL
closure enter here; no Euclidean replacement of the 4-metric. -/
namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeRestConormal
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open Complex Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 350000

def covWeight (i:Fin 4) : ℝ := ![-262144,20736,20736,20736] i
def lorPair (u v:Vec) : ℝ := ∑ i,covWeight i*u i*v i
def hermPair (H K:Mat2) : ℝ := ((H.det+K.det-(H+K).det).re)/2
def bivGram (P Q:Fin 4→Fin 4→ℝ) : ℝ :=
  -(∑ i:Fin 4,∑ j:Fin 4,covWeight i*covWeight j*P i j*Q i j)/2

/-- Actual Lorentz length polarization in the same native Hermitian
coordinates as the original transported normal. -/
theorem cov_pair_exact (u v:Vec) : hermPair (covMatrix u) (covMatrix v)=lorPair u v := by
  simp [hermPair,covMatrix,hermitianFour,Matrix.det_fin_two,Matrix.add_apply,
    lorPair,covWeight,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im]
  ring

theorem rest_det (X:Frame) (H:Mat2) : (restMap X H).det=H.det := by
  change ((X⁻¹).val*H*(X⁻¹).valᴴ).det=H.det
  have h : (X⁻¹.val).det=1 := (X⁻¹).property
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,h]
  simp

theorem rest_pair (X:Frame) (H K:Mat2) :
    hermPair (restMap X H) (restMap X K)=hermPair H K := by
  unfold hermPair
  rw [←map_add,rest_det,rest_det,rest_det]

theorem herm_pair_mink (N M:Benchmark.Four):
    hermPair (hermitianFour N) (hermitianFour M)=Benchmark.mink N M := by
  simp [hermPair,hermitianFour,Matrix.det_fin_two,Matrix.add_apply,
    Benchmark.mink,Benchmark.eu,Complex.mul_re,Complex.mul_im]
  ring

theorem herm_read_spatial (N:Benchmark.Four) :
    normalRead 0 (hermitianFour N)=N.2.1 ∧
    normalRead 1 (hermitianFour N)=N.2.2.1 ∧
    normalRead 2 (hermitianFour N)=N.2.2.2 := by
  change (((LightlikePort.pauli 0*hermitianFour N).trace/2).re=_) ∧
    (((LightlikePort.pauli 1*hermitianFour N).trace/2).re=_) ∧
    (((LightlikePort.pauli 2*hermitianFour N).trace/2).re=_)
  simp [hermitianFour,LightlikePort.pauli,Matrix.mul_apply,Matrix.trace_fin_two,
    Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.div_re] <;> ring

theorem wedge_gram_exact (a b c:Vec) (s r:ℝ) :
    bivGram (fun i j=>s*wedgeEntry a b i j) (fun i j=>r*wedgeEntry a c i j)=
      s*r*(lorPair a b*lorPair a c-lorPair a a*lorPair b c) := by
  simp [bivGram,lorPair,wedgeEntry,Fin.sum_univ_four]
  ring

/-- The actual common SL2 frame removes the time direction of the
physical covectors. Polarization of the Hodge-dual face bivectors
is the native tetrahedral rest-axis Gram. -/
theorem weighted_rest_gram (X:Frame) (a b c:Vec) (w s r:ℝ)
    (h:covMatrix a=w • boostGram X) :
    bivGram (fun i j=>s*wedgeEntry a b i j) (fun i j=>r*wedgeEntry a c i j)=
      s*r*w^2*(∑ k:Fin 3,restAxis X k (covMatrix b)*restAxis X k (covMatrix c)) := by
  let N:=readNormal (restMap X (covMatrix b))
  let M:=readNormal (restMap X (covMatrix c))
  have hA : restMap X (covMatrix a)=hermitianFour (w,0,0,0) := by
    rw [h,map_smul,rest_relative,inv_mul_cancel]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [boostGram,hermitianFour,Complex.real_smul]
  have hB : restMap X (covMatrix b)=hermitianFour N := by
    symm
    apply normal_recovered
    simp [restMap,Matrix.conjTranspose_mul,Matrix.mul_assoc,cov_matrix_hermitian]
  have hC : restMap X (covMatrix c)=hermitianFour M := by
    symm
    apply normal_recovered
    simp [restMap,Matrix.conjTranspose_mul,Matrix.mul_assoc,cov_matrix_hermitian]
  have hR (u v:Vec):lorPair u v=hermPair (restMap X (covMatrix u)) (restMap X (covMatrix v)) := by
    rw [rest_pair,cov_pair_exact]
  rw [wedge_gram_exact,hR a b,hR a c,hR a a,hR b c,hA,hB,hC]
  simp only [herm_pair_mink,restAxis,LinearMap.comp_apply,hB,hC,Fin.sum_univ_three]
  rw [(herm_read_spatial N).1,(herm_read_spatial N).2.1,(herm_read_spatial N).2.2,
    (herm_read_spatial M).1,(herm_read_spatial M).2.1,(herm_read_spatial M).2.2]
  simp [Benchmark.mink,Benchmark.eu]
  ring

theorem normalWedge_rest_gram {f:Flag} {hf:f∈nativeFlags}
    {R:NativeReference f hf} (V:VertexVariation R) (a b c:Tet) (t s r:ℝ) :
    bivGram (fun i j=>s*wedgeEntry (normalCurve V a t) (normalCurve V b t) i j)
      (fun i j=>r*wedgeEntry (normalCurve V a t) (normalCurve V c t) i j)=
      s*r*(W (f:=f) a)^2*(∑ k:Fin 3,
        restAxis (V.frames a t) k (covMatrix (normalCurve V b t))*
        restAxis (V.frames a t) k (covMatrix (normalCurve V c t))) :=
  weighted_rest_gram _ _ _ _ _ _ _ (normalCurve_matrix V a t)

def fluxRead (j k:ℝ) (ξ η:Spinor):ℝ :=
  j*k*∑ i:Fin 3,boundaryAxis i ξ*boundaryAxis i η

theorem fluxRead_diagonal (j:ℝ) (ξ:Spinor) (h:sizeSq ξ=1):
    fluxRead j j ξ ξ=j^2 := by
  unfold fluxRead
  rw [Fin.sum_univ_three]
  have H:=pauli_coordinate_norm ξ
  rw [h] at H
  simp only [←pow_two]
  rw [H]
  ring

#print axioms cov_pair_exact
#print axioms weighted_rest_gram
#print axioms normalWedge_rest_gram
#print axioms fluxRead_diagonal
end
end LQG.Continuum.EPRLNativeFluxGramReadout
