import LQG.Continuum.EPRLNativeRestConormal

namespace LQG.Continuum.EPRLNativeRestRows
noncomputable section
set_option maxHeartbeats 900000
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeRestConormal
open LQG.Continuum.EPRLNativeClosureTransport (charge charge_zero)
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalGroupLinearization
open Complex Matrix Filter
open scoped Topology BigOperators Matrix ComplexConjugate

def covMap:Vec→ₗ[ℝ] Mat2 where
  toFun:=covMatrix
  map_add' n m:=by
    change covMatrix (fun i=>n i+m i)=_
    simpa using cov_matrix_linear n m 1 1
  map_smul' c n:=by
    change covMatrix (fun i=>c*n i)=c • covMatrix n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covMatrix,hermitianFour,Complex.real_smul] <;> push_cast <;> ring

def unitCov (i:Fin 4):Vec:=fun l=>if l=i then 1 else 0

theorem restCov_expansion (X:Frame) (k:Fin 3) (v:Vec):
    restAxis X k (covMatrix v)=∑ i:Fin 4,v i*restAxis X k (covMatrix (unitCov i)) := by
  have hv:v=∑ i:Fin 4,v i • unitCov i:=by
    funext l
    simp only [Finset.sum_apply,Pi.smul_apply,unitCov,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
    simp
  have H:=congrArg ((restAxis X k).comp covMap) hv
  simp only [map_sum,map_smul,LinearMap.comp_apply,covMap,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul] at H
  exact H

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def W (i:Tet):ℝ:=signedWeight (node f i)
include hf in
theorem W_ne (i:Tet):W (f:=f) i≠0:=by
  unfold W signedWeight
  exact mul_ne_zero (by nlinarith [time_sign_square (node f i)])
    (factor_pos (flag_conormal_regular f hf i.val i.isLt).1).ne'

def normalCurve (i:Tet) (t:ℝ):Vec:=matrixCov (W (f:=f) i • boostGram (V.frames i t))
theorem normalCurve_zero (i:Tet):normalCurve V i 0=covector f i:=by
  rw [normalCurve,V.frames0,W,charge_gram_inverse]

theorem normalCurve_matrix (i:Tet) (t:ℝ):covMatrix (normalCurve V i t)=W (f:=f) i • boostGram (V.frames i t) := by
  apply matrix_cov_inverse
  simp [boostGram,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul]

theorem normalCurve_smooth (i:Tet) (l:Fin 4) :
    ContDiffAt ℝ 2 (fun t=>normalCurve V i t l) 0 := by
  have F (a b:Fin 2):ContDiffAt ℝ 2 (fun t=>conj ((V.frames i t).val a b)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 (V.frameSmooth i a b)
  have M (a b:Fin 2):ContDiffAt ℝ 2 (fun t=>(W (f:=f) i • boostGram (V.frames i t)) a b) 0 := by
    simp only [boostGram,Matrix.smul_apply,Complex.real_smul,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
    exact contDiffAt_const.mul (((V.frameSmooth i a 0).mul (F b 0)).add ((V.frameSmooth i a 1).mul (F b 1)))
  have hR (a b:Fin 2) := Complex.reCLM.contDiff.contDiffAt.comp 0 (M a b)
  have hI (a b:Fin 2) := Complex.imCLM.contDiff.contDiffAt.comp 0 (M a b)
  fin_cases l
  · exact ((hR 0 0).add (hR 1 1)).neg.div contDiffAt_const (by norm_num)
  · exact (hR 0 1).div contDiffAt_const (by norm_num)
  · exact (hI 0 1).neg.div contDiffAt_const (by norm_num)
  · exact ((hR 0 0).sub (hR 1 1)).div contDiffAt_const (by norm_num)

theorem restCov_smooth (a:Tet) (k:Fin 3) (v:Vec):
    ContDiffAt ℝ 2 (fun t=>restAxis (V.frames a t) k (covMatrix v)) 0 := by
  have F (i j:Fin 2):ContDiffAt ℝ 2 (fun t=>(V.frames a t)⁻¹.val i j) 0 := by
    have he:∀ t,(V.frames a t)⁻¹.val=(V.frames a t).val.adjugate:=fun _=>rfl
    simp_rw [he,adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> first | exact V.frameSmooth _ _ _ | exact (V.frameSmooth _ _ _).neg
  have C (i j:Fin 2):ContDiffAt ℝ 2 (fun t=>conj ((V.frames a t)⁻¹.val i j)) 0 :=
    Complex.conjCLE.contDiff.contDiffAt.comp 0 (F i j)
  have M (i j:Fin 2):ContDiffAt ℝ 2 (fun t=>((V.frames a t)⁻¹.val * covMatrix v) i j) 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((F i 0).mul contDiffAt_const).add ((F i 1).mul contDiffAt_const)
  have N (i j:Fin 2):ContDiffAt ℝ 2 (fun t=>restMap (V.frames a t) (covMatrix v) i j) 0 := by
    change ContDiffAt ℝ 2 (fun t=>((V.frames a t)⁻¹.val * covMatrix v * (V.frames a t)⁻¹.valᴴ) i j) 0
    have h := ((M i 0).mul (C j 0)).add ((M i 1).mul (C j 1))
    convert h using 1
    funext t
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  have P (i j:Fin 2):ContDiffAt ℝ 2 (fun t=>(LightlikePort.pauli k * restMap (V.frames a t) (covMatrix v)) i j) 0 := by
    have h := (contDiffAt_const (c:=LightlikePort.pauli k i 0)).mul (N 0 j) |>.add ((contDiffAt_const (c:=LightlikePort.pauli k i 1)).mul (N 1 j))
    convert h using 1
    funext t
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  change ContDiffAt ℝ 2 (fun t=>(((LightlikePort.pauli k * restMap (V.frames a t) (covMatrix v)).trace)/2).re) 0
  simp only [trace_fin_two]
  simp_rw [div_eq_mul_inv]
  exact Complex.reCLM.contDiff.contDiffAt.comp (0:ℝ) (((P 0 0).add (P 1 1)).mul (contDiffAt_const (c:=((2:ℂ)⁻¹))))

/-- Exact rest-axis row derivative at a zero physical reference
row, with a genuine moving common tetrahedral frame. -/
theorem restCov_zero_row_derivative (a:Tet) (k:Fin 3) {v:ℝ→Vec} {dv:Vec}
    (v0:v 0=0) (hv:∀ l,HasDerivAt (fun t=>v t l) (dv l) 0):
    HasDerivAt (fun t=>restAxis (V.frames a t) k (covMatrix (v t)))
      (restAxis (V.frames a 0) k (covMatrix dv)) 0 := by
  have hProd (l:Fin 4):HasDerivAt (fun t=>v t l*restAxis (V.frames a t) k (covMatrix (unitCov l)))
      (dv l*restAxis (V.frames a 0) k (covMatrix (unitCov l))) 0 := by
    have hR:=((restCov_smooth V a k (unitCov l)).differentiableAt (by norm_num)).hasDerivAt
    simpa [v0] using (hv l).fun_mul hR
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>hProd l)
  convert h using 1
  · funext t
    exact restCov_expansion _ _ _
  · exact restCov_expansion _ _ _

#print axioms restCov_expansion
#print axioms normalCurve_matrix
#print axioms normalCurve_smooth
#print axioms restCov_zero_row_derivative
end
end LQG.Continuum.EPRLNativeRestRows
