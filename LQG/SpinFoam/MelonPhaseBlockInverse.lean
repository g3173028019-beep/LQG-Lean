import LQG.SpinFoam.MelonRegularTraceSmooth
import LQG.SpinFoam.MelonPhaseLinearCoordinateChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Parameter-preserving inverse-function theorem for the physical
regular phase chart. The six actual eigenphase variables have a
full-rank additive cycle map at angular alignment, as proved by
MelonPhaseLinearCoordinateChart. Off alignment, the smooth
physical return phases may also depend on angular/spectator
variables. The block inverse keeps those spectators *unchanged*
and uses the aligned phase differential to obtain new independent
phase coordinates. This generic Mathlib attachment is pending.
It requires smoothness of the actual physical return near the
chosen frame and a phase branch avoiding zero. -/
namespace LQG.SpinFoam.Melon
open Filter
open scoped Topology
noncomputable section

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

def phaseBlock (L : E≃L[ℝ]E) (B : P→L[ℝ]E) : (E×P)≃L[ℝ](E×P) where
  toLinearEquiv :=
    { toFun:=fun x=>(L x.1+B x.2,x.2)
      invFun:=fun y=>(L.symm (y.1-B y.2),y.2)
      left_inv:=by intro x;apply Prod.ext <;> simp
      right_inv:=by intro y;apply Prod.ext <;> simp
      map_add':=by intro x y;apply Prod.ext <;> simp [map_add,add_assoc,add_left_comm]
      map_smul':=by intro c x;apply Prod.ext <;> simp [map_smul,smul_add] }
  continuous_toFun := by
    exact ((L.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := by
    exact (L.symm.continuous.comp (continuous_fst.sub (B.continuous.comp continuous_snd))).prodMk continuous_snd

def phaseWithSpectators (F : E×P→E) (x : E×P) : E×P :=
  (F x,x.2)

theorem phase_block_derivative_split (D : E×P→L[ℝ]E) (L : E≃L[ℝ]E)
    (h : D.comp (ContinuousLinearMap.inl ℝ E P)=(L:E→L[ℝ]E)) :
    D=(L:E→L[ℝ]E).comp (ContinuousLinearMap.fst ℝ E P)+
      (D.comp (ContinuousLinearMap.inr ℝ E P)).comp (ContinuousLinearMap.snd ℝ E P) := by
  ext x
  let a:E×P:=(x.1,0)
  let b:E×P:=(0,x.2)
  have E0:x=a+b := by apply Prod.ext <;> simp [a,b]
  have H:=congrArg (fun g:E→L[ℝ]E=>g x.1) h
  change D a=L x.1 at H
  change D x=L x.1+D b
  rw [E0,map_add,H]

/-- A smooth phase map whose restriction to perfectly aligned rays
is locally the exact linear cycle map has the expected derivative
with respect to the phase variables alone. -/
theorem aligned_phase_derivative (F : E×P→E) (D : E×P→L[ℝ]E)
    (L : E≃L[ℝ]E) (x0:E) (p0:P) (b:E)
    (hD : HasFDerivAt F D (x0,p0))
    (align : ∀ᶠ x in 𝓝 x0,F (x,p0)=L x+b) :
    D.comp (ContinuousLinearMap.inl ℝ E P)=(L:E→L[ℝ]E) := by
  have A:=hD.comp x0 (hasFDerivAt_prodMk_left x0 p0)
  have B : HasFDerivAt (fun x:E=>L x+b) (L:E→L[ℝ]E) x0 :=
    (L:E→L[ℝ]E).hasFDerivAt.add_const b
  have C := B.congr_of_eventuallyEq align
  exact A.unique C

theorem phase_parameter_local_inverse (F : E×P→E) (D : E×P→L[ℝ]E)
    (L : E≃L[ℝ]E) (x0:E) (p0:P) (b:E)
    (hf : ContDiffAt ℝ ⊤ F (x0,p0))
    (hD : HasFDerivAt F D (x0,p0))
    (align : ∀ᶠ x in 𝓝 x0,F (x,p0)=L x+b) :
    ∃e:OpenPartialHomeomorph (E×P) (E×P),
      (e:E×P→E×P)=phaseWithSpectators F ∧ (x0,p0)∈e.source ∧
      ContDiffAt ℝ ⊤ e.symm (F (x0,p0),p0) ∧
      (∀y∈e.target,(e.symm y).2=y.2) := by
  let B:=D.comp (ContinuousLinearMap.inr ℝ E P)
  let Q:=phaseBlock L B
  have A:=aligned_phase_derivative F D L x0 p0 b hD align
  have S:=phase_block_derivative_split D L A
  have hQ : HasFDerivAt (phaseWithSpectators F) (Q:(E×P)→L[ℝ](E×P)) (x0,p0) := by
    have H:=hD.prodMk (hasFDerivAt_snd (p:=(x0,p0)))
    convert H using 1
    ext x
    simp [Q,phaseBlock,S,B]
  have hF : ContDiffAt ℝ ⊤ (phaseWithSpectators F) (x0,p0) :=
    hf.prodMk contDiffAt_snd
  let e:=hF.toOpenPartialHomeomorph (phaseWithSpectators F) hQ (by simp)
  refine ⟨e,rfl,hF.mem_toOpenPartialHomeomorph_source hQ (by simp),
    hF.to_localInverse hQ (by simp),?_⟩
  intro y hy
  have J:=e.right_inv hy
  change (phaseWithSpectators F (e.symm y))=y at J
  exact congrArg Prod.snd J

#print axioms phase_block_derivative_split
#print axioms aligned_phase_derivative
#print axioms phase_parameter_local_inverse
end
end LQG.SpinFoam.Melon
