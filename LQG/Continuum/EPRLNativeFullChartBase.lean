import LQG.Continuum.EPRLNativeFullLocalAction
import LQG.Continuum.EPRLNativeVertexHessian
import LQG.Continuum.EPRLNativeSewnLoss
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Basis.Prod

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
set_option maxHeartbeats 500000
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLBulkGeometricPencil (tr)
open Complex Matrix Finset Module Filter
open scoped BigOperators Topology Matrix

def triangleFace : Fin 10→Face :=
  ![⟨(3,4),by decide⟩,⟨(2,4),by decide⟩,⟨(2,3),by decide⟩,⟨(1,4),by decide⟩,
    ⟨(1,3),by decide⟩,⟨(1,2),by decide⟩,⟨(0,4),by decide⟩,⟨(0,3),by decide⟩,
    ⟨(0,2),by decide⟩,⟨(0,1),by decide⟩]
theorem triangleFace_bijective:Function.Bijective triangleFace:=by decide +kernel
def faceSlot : Face≃Fin 10 := (Equiv.ofBijective triangleFace triangleFace_bijective).symm

abbrev BoundaryDomain := LocalSlot→ℝ
abbrev FullLocalDomain := BoundaryDomain×LieDomain
abbrev TetraDomain := Fin 5→ℝ

/-- The native boundary chart uses the SAME five independent real
shape coordinates for all four faces of a physical tetrahedron.
Each coherent face chart is referenced to the actual old coherent
vertex; unit normalization is a physical chart property. -/
structure NativeBoundaryChart (S:CriticalConfiguration) where
  front:Face→TetraDomain→Spinor
  back:Face→TetraDomain→Spinor
  front0:∀ e,front e 0=S.D.front e
  back0:∀ e,back e 0=S.D.back e
  frontSmooth:∀ e,ContDiffAt ℝ 2 (front e) 0
  backSmooth:∀ e,ContDiffAt ℝ 2 (back e) 0
  frontUnit:∀ e,∀ᶠ x in 𝓝 0,sizeSq (front e x)=1
  backUnit:∀ e,∀ᶠ x in 𝓝 0,sizeSq (back e x)=1

def tetraCoordinates (b:BoundaryDomain) (a:Tet):TetraDomain:=fun k=>b (.inr (a,k))
@[simp] theorem tetra_coordinates_zero (a:Tet):tetraCoordinates 0 a=0:=rfl
theorem tetra_coordinates_smooth (a:Tet):ContDiff ℝ 2 (fun b:BoundaryDomain=>tetraCoordinates b a) := by
  apply contDiff_pi.mpr
  intro k
  exact contDiff_apply ℝ _ _

def localSpin (f:Flag) (e:Face) (b:BoundaryDomain):ℝ :=
  physicalArea f e.val.1 e.val.2+b (.inl (faceSlot e))
def localEnds (S:CriticalConfiguration) (B:NativeBoundaryChart S) (e:Face) (u:FullLocalDomain):EndData :=
  (S.ends e u.2,(B.front e (tetraCoordinates u.1 e.val.1),B.back e (tetraCoordinates u.1 e.val.2)))
def referenceKernel (S:CriticalConfiguration) (gamma:ℝ) (e:Face):ℂ:=
  actualKernel gamma (S.ends e 0,(S.D.front e,S.D.back e))
def physicalLocalWedge (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ) (e:Face) (u:FullLocalDomain):ℂ:=
  fixedReferenceLog gamma (localSpin f e u.1) (referenceKernel S gamma e) (localEnds S B e u)
def physicalLocalAction (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag) (gamma:ℝ) (u:FullLocalDomain):ℂ :=
  ∑ e:Face,physicalLocalWedge S B f gamma e u

theorem referenceKernel_unit (S:CriticalConfiguration) (gamma:ℝ) (e:Face) (one:∀ e,S.D.twoSpin e=1):
    ‖referenceKernel S gamma e‖=1 := by
  have H:=S.reference_unit (fun _=>gamma/2) e
  simpa [referenceKernel,actualKernel,CriticalConfiguration.K,fieldK,one] using H

theorem localEnds_zero (S:CriticalConfiguration) (B:NativeBoundaryChart S) (e:Face):
    localEnds S B e 0=(S.ends e 0,(S.D.front e,S.D.back e)) := by
  change (S.ends e 0,(B.front e (tetraCoordinates 0 e.val.1),B.back e (tetraCoordinates 0 e.val.2)))=_
  rw [tetra_coordinates_zero,tetra_coordinates_zero,B.front0,B.back0]

theorem localEnds_smooth (S:CriticalConfiguration) (B:NativeBoundaryChart S) (e:Face):
    ContDiffAt ℝ 2 (localEnds S B e) 0 := by
  have hA:ContDiffAt ℝ 2 (fun u:FullLocalDomain=>tetraCoordinates u.1 e.val.1) 0 :=
    ((tetra_coordinates_smooth e.val.1).comp contDiff_fst).contDiffAt
  have hB:ContDiffAt ℝ 2 (fun u:FullLocalDomain=>tetraCoordinates u.1 e.val.2) 0 :=
    ((tetra_coordinates_smooth e.val.2).comp contDiff_fst).contDiffAt
  have hf:ContDiffAt ℝ 2 (fun u:FullLocalDomain=>B.front e (tetraCoordinates u.1 e.val.1)) 0 := by
    have H:ContDiffAt ℝ 2 (B.front e) (tetraCoordinates (0:FullLocalDomain).1 e.val.1):=B.frontSmooth e
    exact H.comp 0 hA
  have hb:ContDiffAt ℝ 2 (fun u:FullLocalDomain=>B.back e (tetraCoordinates u.1 e.val.2)) 0 := by
    have H:ContDiffAt ℝ 2 (B.back e) (tetraCoordinates (0:FullLocalDomain).1 e.val.2):=B.backSmooth e
    exact H.comp 0 hB
  exact ((S.ends_smooth e).comp contDiff_snd).contDiffAt.prodMk (hf.prodMk hb)

set_option maxHeartbeats 400000 in
theorem physicalLocalWedge_smooth (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (e:Face) (one:∀ e,S.D.twoSpin e=1):
    ContDiffAt ℝ 2 (physicalLocalWedge S B f gamma e) 0 := by
  let N:=localEnds S B e
  let J:=fun u:FullLocalDomain=>localSpin f e u.1
  let K:=referenceKernel S gamma e
  let L:=fun p:ℝ×EndData=>fixedReferenceLog gamma p.1 K p.2
  let E:=fun u:FullLocalDomain=>(J u,N u)
  have facts:=(S.atlas e).center_facts 0 0 0
  have ha:(N 0).1.1≠(0,0):=by
    change (localEnds S B e 0).1.1≠(0,0)
    rw [localEnds_zero,S.base]
    exact facts.1
  have hb:(N 0).1.2≠(0,0):=by
    change (localEnds S B e 0).1.2≠(0,0)
    rw [localEnds_zero,S.base]
    exact facts.2.1
  have hK:K≠0:=by
    have he:K=S.K (fun _=>gamma/2) e 0:=by simp [K,referenceKernel,actualKernel,CriticalConfiguration.K,fieldK,one]
    rw [he]
    exact S.reference_nz _ _
  have hSlit:actualKernel gamma (N 0)/K∈slitPlane:=by
    change actualKernel gamma (localEnds S B e 0)/K∈slitPlane
    rw [localEnds_zero]
    change K/K∈slitPlane
    rw [div_self hK]
    exact one_mem_slitPlane
  have hJ:ContDiffAt ℝ 2 J 0:=by
    have hLin:ContDiff ℝ 2 (fun u:FullLocalDomain=>u.1 (.inl (faceSlot e))) :=
      (show ContDiff ℝ 2 (fun b : BoundaryDomain => b (.inl (faceSlot e))) from contDiff_apply ℝ _ _).comp (contDiff_fst : ContDiff ℝ 2 (Prod.fst : FullLocalDomain → BoundaryDomain))
    exact contDiffAt_const.add hLin.contDiffAt
  have hE:ContDiffAt ℝ 2 E 0:=hJ.prodMk (localEnds_smooth S B e)
  have hL:ContDiffAt ℝ 2 L (E 0):=fixed_reference_smooth gamma K (J 0) (N 0) ha hb hSlit
  change ContDiffAt ℝ 2 (L ∘ E) 0
  exact hL.comp 0 hE

theorem physicalLocalAction_smooth (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1):
    ContDiffAt ℝ 2 (physicalLocalAction S B f gamma) 0 :=
  ContDiffAt.sum (fun e _=>physicalLocalWedge_smooth S B f gamma e one)

/-- Literal agreement with the independently proved original
44-variable internal action when ALL actual shared boundary
areas and shapes are held at the true reference. -/
theorem physical_internal_restriction (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (u:LieDomain):
    physicalLocalAction S B f gamma (0,u)=weightedAction S (nativeWeight f) (fun _=>gamma/2) u := by
  unfold physicalLocalAction weightedAction
  apply Finset.sum_congr rfl
  intro e _
  simp [physicalLocalWedge,localSpin,localEnds,tetraCoordinates,fixedReferenceLog,referenceKernel,actualKernel,
    CriticalConfiguration.logK,CriticalConfiguration.K,fieldK,nativeWeight,one,tetra_coordinates_zero,B.front0,B.back0]


#print axioms triangleFace_bijective
#print axioms physicalLocalAction_smooth
#print axioms physical_internal_restriction
end
end LQG.Continuum.EPRLNativeFullChart
