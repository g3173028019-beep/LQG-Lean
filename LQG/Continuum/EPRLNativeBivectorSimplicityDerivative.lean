import LQG.Continuum.EPRLNativeBivectorSimplicity
import LQG.Continuum.EPRLNativeBivectorDerivative

/-! Differentiate the actual geometric simplicity relation in the
original coherent EPRL chart, retaining both the genuine physical
bivector and the varying original Gram normal. -/
namespace LQG.Continuum.EPRLNativeBivectorSimplicityDerivative
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open LQG.Continuum.EPRLNativeBivectorSimplicity
open LQG.Continuum.EPRLNativeBivectorDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeWedgeDerivative
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 250000

lemma matrix_entry_product_first (A B : ℝ→Mat2) (dA dB : Mat2)
    (hA : ∀ a b,HasDerivAt (fun t=>A t a b) (dA a b) 0)
    (hB : ∀ a b,HasDerivAt (fun t=>B t a b) (dB a b) 0)
    (a b : Fin 2) :
    HasDerivAt (fun t=>(A t*B t) a b) ((dA*B 0+A 0*dB) a b) 0 := by
  have h:=((hA a 0).mul (hB 0 b)).add ((hA a 1).mul (hB 1 b))
  convert h using 1
  · funext t
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  · simp [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
    ring

lemma matrix_entry_adjoint_first (A : ℝ→Mat2) (dA : Mat2)
    (hA : ∀ a b,HasDerivAt (fun t=>A t a b) (dA a b) 0)
    (a b : Fin 2) :
    HasDerivAt (fun t=>(A t)ᴴ a b) ((dAᴴ) a b) 0 := by
  have h:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hA b a)
  change HasDerivAt (fun t=>conj (A t b a)) (conj (dA b a)) 0
  convert h using 1 <;> rfl

theorem actual_gram_entry_first {X:ℝ→Frame}
    (hX : ∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0) (a b : Fin 2) :
    HasDerivAt (fun t=>boostGram (X t) a b) (deriv (fun t=>boostGram (X t) a b) 0) 0 := by
  let A : ℝ→Mat2 := fun t=>(X t).val
  let dA : Mat2 := fun i k=>deriv (fun t=>A t i k) 0
  have hA (i k : Fin 2) : HasDerivAt (fun t=>A t i k) (dA i k) 0 :=
    ((hX i k).differentiableAt (by norm_num)).hasDerivAt
  have hP:=matrix_entry_product_first A (fun t=>(A t)ᴴ) dA dAᴴ hA
    (matrix_entry_adjoint_first A dA hA) a b
  change HasDerivAt (fun t=>boostGram (X t) a b) _ 0 at hP
  exact hP.congr_deriv hP.deriv.symm

theorem actual_TransportedBivector_entry_first
    {j:ℝ→ℝ} {X:ℝ→Frame} {ξ:ℝ→Spinor}
    (hj : ContDiffAt ℝ 2 j 0)
    (hX : ∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hx : ContDiffAt ℝ 2 ξ 0) (hu : ∀ᶠ t in 𝓝 0,sizeSq (ξ t)=1)
    (a b : Fin 2) :
    HasDerivAt (fun t=>actualTransportedBivector (j t) (X t) (ξ t) a b)
      (deriv (fun t=>actualTransportedBivector (j t) (X t) (ξ t) a b) 0) 0 := by
  have hξ := (hx.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨v,hv,_⟩:=actual_bivector_first_jet hj hX hξ hξ rfl hu hu a b
  exact hv.congr_deriv hv.deriv.symm

/-- True first-order simplicity of the original transported bivector
and original Lorentz normal. Neither derivative is an abstract input:
both are the actual derivatives of the original physical curves. -/
theorem actual_bivector_simplicity_differential
    {j:ℝ→ℝ} {X:ℝ→Frame} {ξ:ℝ→Spinor}
    (hj : ContDiffAt ℝ 2 j 0)
    (hX : ∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hx : ContDiffAt ℝ 2 ξ 0) (hu : ∀ᶠ t in 𝓝 0,sizeSq (ξ t)=1) :
    let B : ℝ→Mat2:=fun t=>actualTransportedBivector (j t) (X t) (ξ t)
    let N : ℝ→Mat2:=fun t=>boostGram (X t)
    let dB : Mat2:=fun a b=>deriv (fun t=>B t a b) 0
    let dN : Mat2:=fun a b=>deriv (fun t=>N t a b) 0
    dB*N 0+B 0*dN+(dN*(B 0)ᴴ+N 0*dBᴴ)=0 := by
  let B : ℝ→Mat2:=fun t=>actualTransportedBivector (j t) (X t) (ξ t)
  let N : ℝ→Mat2:=fun t=>boostGram (X t)
  let dB : Mat2:=fun a b=>deriv (fun t=>B t a b) 0
  let dN : Mat2:=fun a b=>deriv (fun t=>N t a b) 0
  have hB (a b:Fin 2):HasDerivAt (fun t=>B t a b) (dB a b) 0 :=
    actual_TransportedBivector_entry_first hj hX hx hu a b
  have hN (a b:Fin 2):HasDerivAt (fun t=>N t a b) (dN a b) 0 :=
    actual_gram_entry_first hX a b
  change dB*N 0+B 0*dN+(dN*(B 0)ᴴ+N 0*dBᴴ)=0
  ext a b
  have h1:=matrix_entry_product_first B N dB dN hB hN a b
  have h2:=matrix_entry_product_first N (fun t=>(B t)ᴴ) dN dBᴴ hN
    (matrix_entry_adjoint_first B dB hB) a b
  have hd:=h1.add h2
  have hz : (fun t=>(B t*N t+N t*(B t)ᴴ) a b)=(fun _ : ℝ=>(0:ℂ)) := by
    funext t
    have h:=actual_transported_bivector_simple (j t) (X t) (ξ t)
    change B t*N t+N t*(B t)ᴴ=0 at h
    rw [h,Matrix.zero_apply]
  change HasDerivAt (fun t=>(B t*N t+N t*(B t)ᴴ) a b) _ 0 at hd
  rw [hz] at hd
  have he:=hd.deriv.symm.trans (hasDerivAt_const (0:ℝ) (0:ℂ)).deriv
  simpa only [Matrix.add_apply,Matrix.zero_apply] using he

#print axioms actual_gram_entry_first
#print axioms actual_TransportedBivector_entry_first
#print axioms actual_bivector_simplicity_differential
end
end LQG.Continuum.EPRLNativeBivectorSimplicityDerivative
