import LQG.Continuum.EPRLNativeFullChart

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 400000

def cp1Probe (e:Face) (z:ℂ):FullLocalDomain:=(0,projectiveProbe e z)

lemma cp1Probe_deriv (e:Face) {z:ℝ→ℂ} {dz:ℂ} (h:HasDerivAt z dz 0):
    HasDerivAt (fun s=>cp1Probe e (z s)) (cp1Probe e dz) 0 := by
  unfold cp1Probe projectiveProbe
  apply (hasDerivAt_const (0:ℝ) (0:BoundaryDomain)).prodMk
  apply (hasDerivAt_const (0:ℝ) (0:Fin 4→Triple)).prodMk
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi:i=e <;> simp [hi,h,hasDerivAt_const]

def actualCP1Wedge (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (e:Face) (q:FullLocalDomain) (w:Spinor) (s:ℝ):ℂ :=
  fixedReferenceLog gamma (localSpin f e q.1) (referenceKernel S gamma e)
    ((act (S.M e.val.1 q.2) (spinLine (S.ray e q.2) w s),
      act (S.M e.val.2 q.2) (spinLine (S.ray e q.2) w s)),
      (localEnds S B e q).2)

lemma native_ray_coordinate (S:CriticalConfiguration) (e:Face) (q:LieDomain):
    S.ray e q=transport (S.atlas e).P⁻¹ (chart (q.2 e)) := by
  simp [CriticalConfiguration.ray,cutRay,sharedRay,chart]

lemma cp1_changed_ray (S:CriticalConfiguration) (e:Face) (q:FullLocalDomain) (w:Spinor) :
    let P:Frame:=(S.atlas e).P
    let u:=q.2.2 e
    let ω:=transport P w
    let c:ℝ→ℂ:=fun s=>1+(s:ℂ)*ω.1
    let z:ℝ→ℂ:=fun s=>(u+(s:ℂ)*ω.2)/c s
    ∀ᶠ s in 𝓝 0, c s≠0 ∧
      spinLine (S.ray e q.2) w s=
        scale (c s) (S.ray e (q+cp1Probe e (z s-u)).2) := by
  dsimp only
  let P:Frame:=(S.atlas e).P
  let ω:=transport P w
  let c:ℝ→ℂ:=fun s=>1+(s:ℂ)*ω.1
  let z:ℝ→ℂ:=fun s=>(q.2.2 e+(s:ℂ)*ω.2)/c s
  have hc:ContinuousAt c 0:=by unfold c;fun_prop
  have h0:c 0≠0:=by simp [c]
  filter_upwards [hc.eventually_ne h0] with s hs
  refine ⟨hs,?_⟩
  have hw : transport P⁻¹ ω=w := by
    unfold ω
    rw [←transport_mul_frame,mul_inv_cancel]
    exact Prod.ext (by simp [transport]) (by simp [transport])
  have hz: (q+cp1Probe e (z s-q.2.2 e)).2.2 e=z s := by
    simp [cp1Probe,projectiveProbe]
  change spinLine (S.ray e q.2) w s =
    scale (c s) (S.ray e (q+cp1Probe e (z s-q.2.2 e)).2)
  rw [native_ray_coordinate S,native_ray_coordinate S,hz,←hw,←transport_spinLine,←transport_scale]
  congr 1
  apply Prod.ext
  · simp [chart,spinLine,c,scale,ω]
  · change q.2.2 e+(s:ℂ)*ω.2=c s*z s
    unfold z
    field_simp [hs]


#print axioms cp1_changed_ray

end
end LQG.Continuum.EPRLNativeFullChart
