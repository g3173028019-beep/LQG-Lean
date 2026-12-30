import LQG.Continuum.EPRLNativeMixedGroup
import LQG.Continuum.EPRLNativeBivectorMatching

namespace LQG.Continuum.EPRLNativeClosureTransport
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLNativeBivectorMatching
open Complex Matrix Filter
open scoped Topology BigOperators Matrix ComplexConjugate

/-- The original normalized physical Pauli normal has all three
components of the actual coherent boundary normal. -/
theorem bloch_pauli_expansion (z:Spinor) (hu:sizeSq z=1) :
    blochMatrix z=∑ k:Fin 3,(boundaryAxis k z:ℂ) • LightlikePort.pauli k := by
  have hr:z.1.re^2+z.1.im^2+z.2.re^2+z.2.im^2=1 := by
    simpa [sizeSq,normSq_apply,pow_two,add_assoc] using hu
  rw [blochMatrix,hu,ofReal_one,div_one,Fin.sum_univ_three]
  ext i l
  fin_cases i <;> fin_cases l <;> apply Complex.ext <;>
    simp [rayMatrix,boundaryAxis,axisSpin,act,herm,LightlikePort.pauli,
      Complex.mul_re,Complex.mul_im,Matrix.smul_apply,smul_eq_mul] <;>
    ring_nf at * <;> linarith

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def charge (a:Tet) (k:Fin 3) (t:ℝ):ℝ :=
  nodeCharge (fun e=>V.spin e t) (fun e=>V.front e t) (fun e=>V.back e t) a k

theorem charge_zero (a:Tet) (k:Fin 3):charge V a k 0=0 := by
  unfold charge nodeCharge
  simp only [V.spin0,V.front0,V.back0]
  have hh:=R.closure a k
  convert hh using 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1:e.val.1=a
  · simp [h1]
  · by_cases h2:e.val.2=a <;> simp [h1,h2]

theorem charge_differentiable (a:Tet) (k:Fin 3):DifferentiableAt ℝ (charge V a k) 0 := by
  unfold charge nodeCharge
  refine DifferentiableAt.fun_sum (fun e _=>?_ )
  have hj: DifferentiableAt ℝ (V.spin e) 0 := (V.spinSmooth e).differentiableAt (by norm_num)
  by_cases h1:e.val.1=a
  · simp only [if_pos h1]
    exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.frontSmooth e).differentiableAt (by norm_num)))
  · by_cases h2:e.val.2=a
    · simp only [if_neg h1,if_pos h2]
      exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.backSmooth e).differentiableAt (by norm_num)))
    · simp [h1,h2]

def transportedCharge (a:Tet) (t:ℝ):Mat2 :=
  ∑ k:Fin 3,(I*(charge V a k t:ℂ)) • conjugate (V.frames a t) (LightlikePort.pauli k)

def bodyCharge (a:Tet) (t:ℝ):Mat2 :=
  ∑ k:Fin 3,(I*(charge V a k t:ℂ)) • LightlikePort.pauli k

theorem conjugate_sum_native (X:Frame) (M:Fin 3→Mat2) :
    conjugate X (∑ k,M k)=∑ k,conjugate X (M k) := by
  simp only [conjugate,Matrix.mul_sum,Matrix.sum_mul]

theorem transportedCharge_body (a:Tet) (t:ℝ):
    transportedCharge V a t=conjugate (V.frames a t) (bodyCharge V a t) := by
  simp only [transportedCharge,bodyCharge,conjugate_sum_native,conjugate_smul_native]

theorem conjugate_pauli_smooth (a:Tet) (k:Fin 3) (i l:Fin 2):
    ContDiffAt ℝ 2 (fun t=>conjugate (V.frames a t) (LightlikePort.pauli k) i l) 0 := by
  have h:∀ t,(V.frames a t)⁻¹.val=(V.frames a t).val.adjugate:=fun _=>rfl
  simp only [conjugate,h,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases l <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] <;>
    apply ContDiffAt.add <;> apply ContDiffAt.mul <;> first
    | apply ContDiffAt.add <;> apply ContDiffAt.mul <;> first | exact V.frameSmooth _ _ _ | exact contDiffAt_const
    | exact V.frameSmooth _ _ _
    | exact (V.frameSmooth _ _ _).neg

/-- Actual derivative of the transported closure: frame-motion term
vanishes because the physical reference closure is exactly zero. -/
theorem transportedCharge_derivative (a:Tet) (i l:Fin 2):
    HasDerivAt (fun t=>transportedCharge V a t i l)
      (∑ k:Fin 3,(I*((deriv (charge V a k) (0:ℝ):ℝ):ℂ))*conjugate (V.frames a 0) (LightlikePort.pauli k) i l) 0 := by
  unfold transportedCharge
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro k _
  have hC := ((charge_differentiable V a k).hasDerivAt.ofReal_comp.const_mul I)
  have hP := ((conjugate_pauli_smooth V a k i l).differentiableAt (by norm_num)).hasDerivAt
  have hD:=hC.fun_mul hP
  simpa [charge_zero V a k] using hD

theorem bodyCharge_sum (a:Tet) (t:ℝ)
    (hu:∀ e,sizeSq (V.front e t)=1) (hy:∀ e,sizeSq (V.back e t)=1):
    bodyCharge V a t=∑ e:Face,
      if e.val.1=a then (I*(V.spin e t:ℂ)) • blochMatrix (V.front e t)
      else if e.val.2=a then (I*(V.spin e t:ℂ)) • blochMatrix (V.back e t) else 0 := by
  unfold bodyCharge charge nodeCharge
  simp only [ofReal_sum,Finset.mul_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1:e.val.1=a
  · simp only [h1,ite_true,ofReal_mul,bloch_pauli_expansion _ (hu e),Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  · by_cases h2:e.val.2=a
    · simp only [h1,h2,ite_false,ite_true,ofReal_mul,bloch_pauli_expansion _ (hy e),Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      ring
    · simp [h1,h2]

theorem transportedCharge_sum (a:Tet) (t:ℝ)
    (hu:∀ e,sizeSq (V.front e t)=1) (hy:∀ e,sizeSq (V.back e t)=1):
    transportedCharge V a t=∑ e:Face,
      if e.val.1=a then actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)
      else if e.val.2=a then actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t) else 0 := by
  rw [transportedCharge_body,bodyCharge_sum V a t hu hy]
  simp only [conjugate,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1:e.val.1=a
  · simp [h1,actualTransportedBivector,conjugate,Matrix.mul_smul,Matrix.smul_mul]
  · by_cases h2:e.val.2=a
    · simp [h1,h2,actualTransportedBivector,conjugate,Matrix.mul_smul,Matrix.smul_mul]
    · simp [h1,h2]

theorem all_transportedCharge_faces (t:ℝ)
    (hu:∀ e,sizeSq (V.front e t)=1) (hy:∀ e,sizeSq (V.back e t)=1):
    ∑ a:Tet,transportedCharge V a t=∑ e:Face,
      (actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
        actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) := by
  simp_rw [transportedCharge_sum V _ t hu hy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hne:e.val.1≠e.val.2:=e.property.ne
  let A:=actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)
  let B:=actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)
  have h:(fun a:Tet=>if e.val.1=a then A else if e.val.2=a then B else 0)=
      fun a=>(if e.val.1=a then A else 0)+(if e.val.2=a then B else 0) := by
    funext a
    by_cases h1:e.val.1=a
    · have h2:e.val.2≠a:=by rw [←h1];exact hne.symm
      simp [h1,h2]
    · simp [h1]
  change (∑ a:Tet,if e.val.1=a then A else if e.val.2=a then B else 0)=A+B
  rw [h,Finset.sum_add_distrib]
  simp


/-- On the genuine five-node/ten-face native incidence graph, four
node closure derivatives and actual oriented transported bivector
matching force the fifth node closure derivative. This removes the
gauge anchor without adding its three equations as hypotheses. -/
theorem anchor_node_closure (anchor:Tet)
    (hOther:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (charge V a k) 0=0)
    (matching:∀ e:Face,∀ i l:Fin 2,HasDerivAt (fun t=>
      (actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
        actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) i l) 0 0) :
    ∀ k:Fin 3,deriv (charge V anchor k) 0=0 := by
  have hu:∀ᶠ t in 𝓝 0,∀ e,sizeSq (V.front e t)=1:=Filter.eventually_all.mpr V.unitFront
  have hy:∀ᶠ t in 𝓝 0,∀ e,sizeSq (V.back e t)=1:=Filter.eventually_all.mpr V.unitBack
  let D(a:Tet)(i l:Fin 2):ℂ:=∑ k:Fin 3,(I*((deriv (charge V a k) (0:ℝ):ℝ):ℂ))*
      conjugate (V.frames a 0) (LightlikePort.pauli k) i l
  have hD:∀ a i l,HasDerivAt (fun t=>transportedCharge V a t i l) (D a i l) 0 :=
    transportedCharge_derivative V
  have hsum:∀ i l,∑ a:Tet,D a i l=0 := by
    intro i l
    have hEq:(fun t=>∑ a:Tet,transportedCharge V a t i l)=ᶠ[𝓝 0]
      (fun t=>∑ e:Face,(actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
        actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) i l) := by
      filter_upwards [hu,hy] with t hU hY
      have H:=congrArg (fun M:Mat2=>M i l) (all_transportedCharge_faces V t hU hY)
      simpa only [Matrix.sum_apply] using H
    have hs1:=HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>hD a i l)
    have hs2:=HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>matching e i l)
    have hh:=hs1.deriv.symm.trans (hEq.deriv_eq.trans hs2.deriv)
    simpa using hh
  have hA:∀ i l,D anchor i l=0 := by
    intro i l
    have hSingle: (∑ a:Tet,D a i l)=D anchor i l := by
      apply Finset.sum_eq_single anchor
      · intro a _ ha
        simp [D,hOther a ha]
      · simp
    exact hSingle.symm.trans (hsum i l)
  let B : Mat2:=∑ k:Fin 3,(I*((deriv (charge V anchor k) (0:ℝ):ℝ):ℂ)) • LightlikePort.pauli k
  have hB:conjugate (V.frames anchor 0) B=0 := by
    simp only [B,conjugate_sum_native,conjugate_smul_native]
    ext i l
    simpa [D,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hA i l
  have hZ:B=0 := by
    have hh:=congrArg (conjugate (V.frames anchor 0)⁻¹) hB
    rw [undo_conjugate] at hh
    simpa [conjugate] using hh
  intro k
  fin_cases k
  · have H:=congrArg (fun M:Mat2=>(M 0 1).im) hZ
    simpa [B,Fin.sum_univ_three,LightlikePort.pauli,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] using H
  · have H:=congrArg (fun M:Mat2=>(M 0 1).re) hZ
    simpa [B,Fin.sum_univ_three,LightlikePort.pauli,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] using H
  · have H:=congrArg (fun M:Mat2=>(M 0 0).im) hZ
    simpa [B,Fin.sum_univ_three,LightlikePort.pauli,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] using H

#print axioms anchor_node_closure

#print axioms bloch_pauli_expansion
#print axioms transportedCharge_derivative
#print axioms all_transportedCharge_faces
end
end LQG.Continuum.EPRLNativeClosureTransport
