import LQG.Continuum.EPRLNativeCP1RayRetraction

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 400000

lemma cp1_changed_wedge (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (e:Face) (q:FullLocalDomain) (w:Spinor) :
    let P:Frame:=(S.atlas e).P
    let u:=q.2.2 e
    let ω:=transport P w
    let c:ℝ→ℂ:=fun s=>1+(s:ℂ)*ω.1
    let z:ℝ→ℂ:=fun s=>(u+(s:ℂ)*ω.2)/c s
    actualCP1Wedge S B f gamma e q w=ᶠ[𝓝 0]
      fun s=>physicalLocalWedge S B f gamma e (q+cp1Probe e (z s-u)) := by
  dsimp only
  filter_upwards [cp1_changed_ray S e q w] with s hs
  let z:ℂ:=(q.2.2 e+(s:ℂ)*(transport (S.atlas e).P w).2)/
    (1+(s:ℂ)*(transport (S.atlas e).P w).1)
  let q':FullLocalDomain:=q+cp1Probe e (z-q.2.2 e)
  have heQ:q'.1=q.1:=by simp [q',cp1Probe]
  have hN (i:Tet):node q'.2 i=node q.2 i := by
    unfold q' cp1Probe
    simpa using nodes_probe q.2 e 1 1 (z-q.2.2 e) i
  have hFm(i:Tet):S.M i q'.2=S.M i q.2:=by unfold CriticalConfiguration.M;rw [hN]
  have hR:=hs.2
  change spinLine (S.ray e q.2) w s=scale (1+(s:ℂ)*(transport (S.atlas e).P w).1) (S.ray e q'.2) at hR
  change actualCP1Wedge S B f gamma e q w s=physicalLocalWedge S B f gamma e q'
  unfold actualCP1Wedge physicalLocalWedge
  rw [heQ]
  have hEnds:localEnds S B e q'=(S.ends e q'.2,(localEnds S B e q).2):=by
    unfold localEnds
    rw [heQ]
  rw [hEnds]
  unfold fixedReferenceLog
  rw [hR,act_scale,act_scale]
  simp only [CriticalConfiguration.ends,hFm]
  unfold actualKernel
  exact congrArg (fun K:ℂ => (2 * localSpin f e q.1) • Complex.log (K/referenceKernel S gamma e))
    (coherentKernel_scale 1 (gamma/2) hs.1 _ _ _ _)

lemma cp1_other_wedge (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (e i:Face) (hi:i≠e) (q:FullLocalDomain) (z:ℂ):
    physicalLocalWedge S B f gamma i (q+cp1Probe e z)=physicalLocalWedge S B f gamma i q := by
  have heQ:(q+cp1Probe e z).1=q.1:=by simp [cp1Probe]
  have hN (a:Tet):node (q+cp1Probe e z).2 a=node q.2 a := by
    unfold cp1Probe
    simpa using nodes_probe q.2 e 1 1 z a
  have hm(a:Tet):S.M a (q+cp1Probe e z).2=S.M a q.2:=by unfold CriticalConfiguration.M;rw [hN]
  have hr:S.ray i (q+cp1Probe e z).2=S.ray i q.2:=by
    rw [native_ray_coordinate S,native_ray_coordinate S]
    simp [cp1Probe,projectiveProbe,hi]
  have ht:S.ends i (q+cp1Probe e z).2=S.ends i q.2:=by simp only [CriticalConfiguration.ends,hm,hr]
  unfold physicalLocalWedge localEnds
  rw [ht,heQ]


#print axioms cp1_changed_wedge
#print axioms cp1_other_wedge

end
end LQG.Continuum.EPRLNativeFullChart
