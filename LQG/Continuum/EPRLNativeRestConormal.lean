import LQG.Continuum.EPRLNativeConormalCompletion
import LQG.Continuum.EPRLNativeOriginalLinearizedEquations
import LQG.SpinFoam.GeometricClosure

namespace LQG.Continuum.EPRLNativeRestConormal
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeFullRealLoss
open Complex Matrix Filter
open scoped Topology BigOperators Matrix ComplexConjugate

/-- Actual invertible Hermitian-coordinate realization of the
unnormalized native barycentric covector. The primitive metric
conversion is exactly invMetricI followed by the physical frame. -/
def covMatrix (n:Vec):Mat2 :=
  hermitianFour (-512*n 0,144*n 1,144*n 2,144*n 3)

def matrixCov (H:Mat2):Vec :=
  ![-((H 0 0).re+(H 1 1).re)/1024,(H 0 1).re/144,-(H 0 1).im/144,
    ((H 0 0).re-(H 1 1).re)/288]

theorem cov_matrix_inverse (n:Vec):matrixCov (covMatrix n)=n := by
  funext i
  fin_cases i <;> simp [matrixCov,covMatrix,hermitianFour,Complex.mul_re,Complex.mul_im] <;> ring

theorem matrix_cov_inverse (H:Mat2) (h:Hᴴ=H):covMatrix (matrixCov H)=H := by
  have r (i j:Fin 2):conj (H j i)=H i j:=congrFun (congrFun h i) j
  have h0:(H 0 0).im=0 := by have hh:=congrArg Complex.im (r 0 0);simp at hh;linarith
  have h1:(H 1 1).im=0 := by have hh:=congrArg Complex.im (r 1 1);simp at hh;linarith
  have h10:H 1 0=conj (H 0 1):=(r 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrixCov,covMatrix,hermitianFour,Complex.mul_re,Complex.mul_im,h0,h1,h10] <;> ring

theorem cov_matrix_linear (n m:Vec) (s t:ℝ):
    covMatrix (fun i=>s*n i+t*m i)=s • covMatrix n+t • covMatrix m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covMatrix,hermitianFour,Complex.real_smul] <;> push_cast <;> ring

theorem cov_matrix_native (f:Flag) (i:Tet) : covMatrix (covector f i)=hermitianFour (rawFour (node f i)) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [covMatrix,covector,EPRLNativeMetricDifferential.castPoint,rawFour,node,invMetricI,hermitianFour] <;> push_cast <;> ring

theorem charge_gram_inverse (f:Flag) (hf:f∈nativeFlags) (i:Tet):
    matrixCov (signedWeight (node f i) • boostGram (nativeFrame f hf i))=covector f i := by
  rw [signed_gram_eq,←cov_matrix_native,cov_matrix_inverse]

/-- Zero spatial components in the actual SL2 node rest frame
force proportionality to its original physical future normal.
No independent classical normal is assigned to the coherent state. -/
theorem rest_zero_iff_proportional (X:Frame) (H:Mat2) (h:Hᴴ=H)
    (zero:∀ k:Fin 3,restAxis X k H=0):
    ∃ c:ℝ,H=c • boostGram X := by
  let Z:=restMap X H
  have hZ: Zᴴ=Z := by simp [Z,restMap,Matrix.conjTranspose_mul,Matrix.mul_assoc,h]
  have r (i j:Fin 2):conj (Z j i)=Z i j:=congrFun (congrFun hZ i) j
  have z0:(Z 0 0).im=0 := by have hh:=congrArg Complex.im (r 0 0);simp at hh;linarith
  have z1:(Z 1 1).im=0 := by have hh:=congrArg Complex.im (r 1 1);simp at hh;linarith
  have z10:Z 1 0=conj (Z 0 1):=(r 1 0).symm
  have hk (k:Fin 3):normalRead k Z=0:=zero k
  have hR:(Z 0 1).re=0 := by
    have H0:=hk 0
    change (( (LightlikePort.pauli _ * Z).trace / 2).re = 0) at H0
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at H0
    simp [LightlikePort.pauli,z10,Complex.div_re,Complex.mul_re,Complex.mul_im] at H0
    linarith
  have hI:(Z 0 1).im=0 := by
    have H0:=hk 1
    change (( (LightlikePort.pauli _ * Z).trace / 2).re = 0) at H0
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at H0
    simp [LightlikePort.pauli,z10,Complex.div_re,Complex.mul_re,Complex.mul_im] at H0
    linarith
  have hd:(Z 0 0).re=(Z 1 1).re := by
    have H0:=hk 2
    change (( (LightlikePort.pauli _ * Z).trace / 2).re = 0) at H0
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at H0
    simp [LightlikePort.pauli,z10,Complex.div_re,Complex.mul_re,Complex.mul_im] at H0
    linarith
  let c:ℝ:=(Z 0 0).re
  have hscalar:Z=c • (1:Mat2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [c,z0,z1,z10,hR,hI,hd,Complex.real_smul]
  refine ⟨c,?_⟩
  have hcancel:X.val*X⁻¹.val=(1:Mat2) := by change (X*X⁻¹).val=_;simp
  have hcancel':(X⁻¹).valᴴ*X.valᴴ=(1:Mat2) := by rw [←Matrix.conjTranspose_mul,hcancel,Matrix.conjTranspose_one]
  have E:=congrArg (fun M:Mat2=>X.val*M*X.valᴴ) hscalar
  change X.val*((X⁻¹).val*H*(X⁻¹).valᴴ)*X.valᴴ=X.val*(c • (1:Mat2))*X.valᴴ at E
  have hCancel : X.val*((X⁻¹).val*H*(X⁻¹).valᴴ)*X.valᴴ=H := by
    rw [←Matrix.mul_assoc X.val ((X⁻¹).val*H) ((X⁻¹).valᴴ),←Matrix.mul_assoc X.val (X⁻¹).val H,hcancel,Matrix.one_mul,
      Matrix.mul_assoc,hcancel',Matrix.mul_one]
  rw [hCancel] at E
  simpa [boostGram,Matrix.mul_smul,smul_mul_assoc] using E

theorem cov_matrix_hermitian (n:Vec) : (covMatrix n)ᴴ=covMatrix n := hermitianFour_self _

theorem native_row_rest_wedge (f:Flag) (hf:f∈nativeFlags) (i:Tet) (v:Vec)
    (h:∀ k:Fin 3,restAxis (nativeFrame f hf i) k (covMatrix v)=0):
    wedgeVanishing (covector f i) v := by
  obtain ⟨c,hc⟩:=rest_zero_iff_proportional (nativeFrame f hf i) (covMatrix v) (cov_matrix_hermitian v) h
  let w:=signedWeight (node f i)
  have hw:w≠0:=by
    dsimp [w,signedWeight]
    exact mul_ne_zero (by nlinarith [time_sign_square (node f i)])
      (factor_pos (flag_conormal_regular f hf i.val i.isLt).1).ne'
  have hv:covMatrix v=(c/w) • covMatrix (covector f i) := by
    rw [hc,cov_matrix_native,←signed_gram_eq f hf i,smul_smul,div_mul_cancel₀ _ hw]
  have hscale:covMatrix (fun l=>(c/w)*covector f i l)=(c/w) • covMatrix (covector f i) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [covMatrix,hermitianFour,Complex.real_smul] <;> push_cast <;> ring
  rw [←hscale] at hv
  have h' := congrArg matrixCov hv
  simp only [cov_matrix_inverse] at h'
  rw [h']
  intro a b
  ring

#print axioms matrix_cov_inverse
#print axioms charge_gram_inverse
#print axioms rest_zero_iff_proportional
#print axioms native_row_rest_wedge
end
end LQG.Continuum.EPRLNativeRestConormal
