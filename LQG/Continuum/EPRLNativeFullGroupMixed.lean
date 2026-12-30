import LQG.Continuum.EPRLNativeGroupRetraction
import LQG.Continuum.EPRLNativeGroupRetractionSmooth
import LQG.Continuum.EPRLNativeGroupRotationSmooth
import LQG.Continuum.EPRLNativeFullChartVariation
import LQG.Continuum.EPRLNativeMovingProbe

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLNativeFullLocalAction
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeSelectedRatio
open Complex Matrix Filter Finset
open scoped Matrix Topology BigOperators ComplexConjugate
set_option maxHeartbeats 500000

def selectedGen (S:CriticalConfiguration) (v:FullLocalDomain) (a:Fin 4) (k:Fin 3) (t:ℝ):Mat2:=bodyRotation (fullMovingFrame S a.succ (t • v.2)) k
theorem selected_gen_smooth (S:CriticalConfiguration) (v:FullLocalDomain) (a:Fin 4) (k:Fin 3):∀ i j:Fin 2,ContDiffAt ℝ 2 (fun t:ℝ=>selectedGen S v a k t i j) 0:=
  bodyRotation_smooth (fullMovingFrame_line_smooth S a.succ v.2) k

def groupCoordinateProbe (S:CriticalConfiguration) (v:FullLocalDomain) (a:Fin 4) (k:Fin 3) (p:ℝ×ℝ):FullLocalDomain:=
  (p.1 • v.1, ((fun i=>if i=a then nativeRecenter (p.1 • v.2.1 i)
      (selectedGen S v a k p.1) p.2 else p.1 • v.2.1 i),p.1 • v.2.2))

theorem groupCoordinateProbe_base (S:CriticalConfiguration) (v:FullLocalDomain) (a:Fin 4) (k:Fin 3) (t:ℝ):
    groupCoordinateProbe S v a k (t,0)=t • v:=by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      simp [groupCoordinateProbe,native_recenter_base]
    · rfl

theorem groupCoordinateProbe_smooth (S:CriticalConfiguration) (v:FullLocalDomain) (a:Fin 4) (k:Fin 3):
    ContDiffAt ℝ 2 (groupCoordinateProbe S v a k) 0 ∧
    (∀ᶠ p:ℝ×ℝ in 𝓝 0,(coordinateRaw (p.1 • v.2.1 a)*raw 1
      (readJet (selectedGen S v a k p.1)) p.2) 1 1≠0):=by
  have H:=native_recenter_smooth (x:=fun t:ℝ=>t • v.2.1 a)
    (G:=selectedGen S v a k)
    (contDiff_id.smul_const _).contDiffAt (selected_gen_smooth S v a k) (zero_smul _ _)
  refine ⟨?_,H.2⟩
  apply ContDiffAt.prodMk (contDiffAt_fst.smul_const _)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    by_cases hi:i=a
    · subst i;simpa [groupCoordinateProbe] using H.1
    · simpa [groupCoordinateProbe,hi] using (contDiffAt_fst.smul_const (v.2.1 i):ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>p.1 • v.2.1 i) 0)
  · exact contDiffAt_fst.smul_const _

variable {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
  (hframe:S.D.frame=nativeFrame f hf)
  (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
  (B:NativeBoundaryChart S) (v:FullLocalDomain)

local notation "VVV" => fullChartVariation S hframe hclose B v

theorem group_probe_physical_matrix (a:Fin 4) (k:Fin 3) (p:ℝ×ℝ)
    (hn:(coordinateRaw (p.1 • v.2.1 a)*raw 1 (readJet (selectedGen S v a k p.1)) p.2) 1 1≠0)
    (i:Tet):
    S.M i (groupCoordinateProbe S v a k p).2=
      commonMatrix ((VVV).frames i p.1) (nativeNodeGen VVV a.succ k i p.1) p.2:=by
  have H:coordinateRaw (GroupHessian.node (groupCoordinateProbe S v a k p).2 i)=
      coordinateRaw (GroupHessian.node (p.1 • v.2) i)*raw 1 (readJet (nativeNodeGen VVV a.succ k i p.1)) p.2:=by
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [GroupHessian.node,nativeNodeGen,nodeProbe,raw_zero_velocity,(Fin.succ_ne_zero a).symm]
    · by_cases hj:j=a
      · subst j
        simp only [GroupHessian.node,Fin.cases_succ,groupCoordinateProbe,if_pos rfl,Prod.smul_fst,Pi.smul_apply,
          nativeNodeGen,nodeProbe,nativeFrameCurve,selectedGen]
        exact native_recenter_exact _ _ _ hn
      · have hh:j.succ≠a.succ:=fun he=>hj (Fin.succ_injective _ he)
        simp [GroupHessian.node,groupCoordinateProbe,hj,hh,nativeNodeGen,nodeProbe,raw_zero_velocity]
  change (S.D.frame i).valᴴ*coordinateRaw (GroupHessian.node _ i)=_
  rw [H,←mul_assoc]
  change S.M i (p.1 • v.2)*raw 1 (readJet (nativeNodeGen VVV a.succ k i p.1)) p.2=_
  rw [←fullMovingFrame_adjoint]
  rfl

theorem group_probe_physical_action (a:Fin 4) (k:Fin 3) (gamma:ℝ) (p:ℝ×ℝ)
    (hn:(coordinateRaw (p.1 • v.2.1 a)*raw 1 (readJet (selectedGen S v a k p.1)) p.2) 1 1≠0):
    physicalLocalAction S B f gamma (groupCoordinateProbe S v a k p)=
      nodeVertex VVV gamma a.succ k p.1 p.2:=by
  have ray (e:Face):S.ray e (groupCoordinateProbe S v a k p).2=(VVV).rays e p.1:=rfl
  have E0 (e:Face):referenceKernel S gamma e=refK VVV gamma e:=by
    rw [refK,actualEndData,←fullChartVariation_ends S hframe hclose B v e 0,zero_smul,localEnds_zero]
    rfl
  unfold physicalLocalAction nodeVertex
  apply Finset.sum_congr rfl
  intro e _
  have E:localEnds S B e (groupCoordinateProbe S v a k p)=nodeData VVV a.succ k e p.1 p.2:=by
    unfold localEnds CriticalConfiguration.ends nodeData movingEnd
    rw [group_probe_physical_matrix S hframe hclose B v a k p hn,group_probe_physical_matrix S hframe hclose B v a k p hn,ray]
    rfl
  rw [physicalLocalWedge,nodeWedge,E0,E]
  rfl

theorem actual_full_group_mixed_zero (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1)
    (g:∀ p:LieDomain,fderiv ℝ (physicalLocalAction S B f gamma) 0 (0,p)=0)
    (h:∀ p:LieDomain,hessian (physicalLocalAction S B f gamma) v (0,p)=0)
    (a:Fin 4) (k:Fin 3):
    deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve VVV t) (fun e=>(VVV).spin e t)
      (fun e=>(VVV).rays e t) (fun e=>(VVV).front e t) (fun e=>(VVV).back e t) a.succ k) 0=0:=by
  let P:=groupCoordinateProbe S v a k
  have H:=groupCoordinateProbe_smooth S v a k
  have hmix:=moving_probe_mixed_zero (physicalLocalAction_smooth S B f gamma one) v g h H.1
    (groupCoordinateProbe_base S v a k) (fun _ _=>rfl)
  have HE:∀ᶠ p:ℝ×ℝ in 𝓝 0,physicalLocalAction S B f gamma (P p)=nodeVertex VVV gamma a.succ k p.1 p.2:=
    H.2.mono fun p hp=>group_probe_physical_action S hframe hclose B v a k gamma p hp
  rw [show (0:ℝ×ℝ)=(0,0) by rfl,nhds_prod_eq] at HE
  obtain ⟨A,hA,D,hD,hE⟩:=Filter.eventually_prod_iff.mp HE
  have E: (fun t:ℝ=>(deriv (fun s:ℝ=>physicalLocalAction S B f gamma (P (t,s))) 0).im)=ᶠ[𝓝 0]
    (fun t:ℝ=>(deriv (nodeVertex VVV gamma a.succ k t) 0).im):=by
    filter_upwards [hA] with t ht
    have ee:(fun s:ℝ=>physicalLocalAction S B f gamma (P (t,s)))=ᶠ[𝓝 0] (nodeVertex VVV gamma a.succ k t):=
      hD.mono fun s hs=>hE ht hs
    exact congrArg Complex.im ee.deriv_eq
  rw [←literal_native_group_mixed VVV gamma a.succ k,←E.deriv_eq]
  exact hmix

#print axioms actual_full_group_mixed_zero
end
end LQG.Continuum.EPRLNativeFullChart
