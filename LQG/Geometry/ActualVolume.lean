import LQG.Geometry.ActualAL
import LQG.Geometry.ALVolumeSpectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

namespace LQG.Geometry.ActualVolume
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss LQG.Geometry.ALFinite
open LQG.Geometry.ActualAL LQG.Geometry.FiniteLegGauss LQG.Geometry.SpinParity
open LQG.Geometry.FluxTetrahedron
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Standard AL factor for unordered triples counted once. κ=8πγℓP². -/
def shape (κ r : ℝ) : ℝ := Real.sqrt (κ^3*|r|/8)
def Vop (κ : ℝ) (n : ι→ℕ) (T : ι→V) := cfc (shape κ) (actualQ n T)
def Vinv (κ : ℝ) (n : ι→ℕ) (T : ι→V) := cfc (fun r => (shape κ r)⁻¹) (actualQ n T)

theorem herm (n : ι→ℕ) (T : ι→V) : (actualQ n T).IsHermitian := actual_herm n T

theorem func_closed (n : ι→ℕ) (T : ι→V) (f : ℝ→ℝ) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) : gauss (geomLegs n) (cfc f (actualQ n T)*ᵥv) := by
  intro a
  have h := raw_invariant (geomLegs n) (fun b => ∑ k, geomLegs n k b)
    (fun b i c=>total_br (dim n) (fun k=>localSpin (n k)) (fun k=>local_lie (n k)) i b c)
    triples (orientation T) a
  change br (∑ k, geomLegs n k a) (actualQ n T)=0 at h
  rw [br,sub_eq_zero] at h
  have hc : Commute (actualQ n T) (∑ k, geomLegs n k a) := h.symm
  have hp := hc.cfc_real f
  rw [mulVec_mulVec,← hp.eq,← mulVec_mulVec,hv a,mulVec_zero]

theorem V_closed (κ : ℝ) (n : ι→ℕ) (T : ι→V) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) : gauss (geomLegs n) (Vop κ n T*ᵥv) := func_closed n T _ v hv

theorem V_positive (κ : ℝ) (n : ι→ℕ) (T : ι→V) : 0≤Vop κ n T := by
  unfold Vop shape
  exact cfc_nonneg (fun x _=>Real.sqrt_nonneg _)

theorem V_eigen (κ : ℝ) (n : ι→ℕ) (T : ι→V) (v : SpinBasis n→ℂ) (r : ℝ)
    (h : actualQ n T*ᵥv=(r:ℂ) • v) : Vop κ n T*ᵥv=(shape κ r:ℂ) • v := by
  unfold Vop
  rw [(herm n T).cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ (actual_herm n T) _ _ _ h

theorem V_square (κ : ℝ) (hk : 0≤κ) (n : ι→ℕ) (T : ι→V) :
    Vop κ n T * Vop κ n T = cfc (fun r:ℝ => κ^3*|r|/8) (actualQ n T) := by
  unfold Vop
  rw [← cfc_mul (shape κ) (shape κ) (actualQ n T) (by unfold shape; fun_prop) (by unfold shape; fun_prop)]
  apply cfc_congr
  intro x _
  exact Real.mul_self_sqrt (by positivity : 0≤κ^3*|x|/8)

theorem inverse_zero (κ : ℝ) (n : ι→ℕ) (T : ι→V) (v : SpinBasis n→ℂ)
    (hv : actualQ n T*ᵥv=0) : Vinv κ n T*ᵥv=0 := by
  unfold Vinv
  rw [(herm n T).cfc_eq]
  have e := ALVolumeSpectral.function_on_eigen _ (actual_herm n T) (fun x=>(shape κ x)⁻¹) v 0 (by simpa using hv)
  simpa [shape] using e

theorem jac_invert (u v w : V) : jac (-u) (-v) (-w)=-jac u v w := by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring

theorem orientation_invert (T : ι→V) (t : Triple ι) : orientation (-T) t=-orientation T t := by
  unfold orientation
  simp only [Pi.neg_apply,jac_invert]
  by_cases h : 0<jac (T t.1) (T t.2.1) (T t.2.2) <;>
   by_cases h' : jac (T t.1) (T t.2.1) (T t.2.2)<0 <;>
   simp [h,h',neg_pos,neg_lt_zero] <;> linarith

theorem Q_invert (n : ι→ℕ) (T : ι→V) : actualQ n (-T)=-actualQ n T := by
  simp only [actualQ,raw,orientation_invert,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]

theorem V_invert (κ : ℝ) (n : ι→ℕ) (T : ι→V) : Vop κ n (-T)=Vop κ n T := by
  unfold Vop
  rw [Q_invert,← cfc_comp_neg (shape κ) (actualQ n T) (by unfold shape; fun_prop) (herm n T).isSelfAdjoint]
  simp only [shape,abs_neg]
  rfl

#print axioms func_closed
#print axioms V_closed
#print axioms V_positive
#print axioms V_eigen
#print axioms V_square
#print axioms inverse_zero
#print axioms Q_invert
#print axioms V_invert
end
end LQG.Geometry.ActualVolume
