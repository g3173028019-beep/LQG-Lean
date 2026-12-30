import LQG.Continuum.EPRLNativeCP1ActionRetraction
import LQG.Continuum.EPRLNativeMovingProbe

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open Complex Filter
open scoped Topology BigOperators
set_option maxHeartbeats 400000

/-- Actual normalized coordinate path for moving one original raw
CP1 spinor direction while keeping the physical boundary unchanged. -/
def actualCP1MovingPath (e:Face) (v:FullLocalDomain) (ω:Spinor) (p:ℝ×ℝ):FullLocalDomain :=
  p.1 • v + cp1Probe e (((p.1:ℂ)*v.2.2 e+(p.2:ℂ)*ω.2)/(1+(p.2:ℂ)*ω.1)-
    (p.1:ℂ)*v.2.2 e)

lemma actual_cp1_moving_smooth (e:Face) (v:FullLocalDomain) (ω:Spinor):
    ContDiffAt ℝ 2 (actualCP1MovingPath e v ω) 0 := by
  have hT:ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>(p.1:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 contDiffAt_fst
  have hS:ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>(p.2:ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 contDiffAt_snd
  let Z : ℝ×ℝ→ℂ := fun p=>(p.1:ℂ)*v.2.2 e
  let N : ℝ×ℝ→ℂ := fun p=>Z p+(p.2:ℂ)*ω.2
  let D : ℝ×ℝ→ℂ := fun p=>1+(p.2:ℂ)*ω.1
  let Q : ℝ×ℝ→ℂ := fun p=>N p/D p-Z p
  have hZ:ContDiffAt ℝ 2 Z 0 := hT.mul contDiffAt_const
  have hN:ContDiffAt ℝ 2 N 0 := hZ.add (hS.mul contDiffAt_const)
  have hD:ContDiffAt ℝ 2 D 0 := contDiffAt_const.add (hS.mul contDiffAt_const)
  have hD0:D 0≠0:=by simp [D]
  have hQ:ContDiffAt ℝ 2 Q 0:=by
    unfold Q
    simp only [div_eq_mul_inv]
    exact (hN.mul (hD.inv hD0)).sub hZ
  have hC : ContDiffAt ℝ 2 (fun p=>cp1Probe e (Q p)) 0 := by
    unfold cp1Probe projectiveProbe
    apply contDiffAt_const.prodMk
    apply contDiffAt_const.prodMk
    apply contDiffAt_pi.mpr
    intro i
    by_cases hi:i=e
    · simpa [hi] using hQ
    · simp [hi]
      exact contDiffAt_const
  have hlin:ContDiffAt ℝ 2 (fun p:ℝ×ℝ=>p.1 • v) 0 :=contDiffAt_fst.smul contDiffAt_const
  exact hlin.add hC

/-- The actual mixed CP1 row for arbitrary original spinor direction.
Both base and first-order internal stationarity are used, since the
normalized complex projective tangent depends on the metric direction. -/
theorem actual_cp1_mixed_zero (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (one:∀e,S.D.twoSpin e=1) (v:FullLocalDomain) (e:Face) (w:Spinor)
    (hbase:∀ p:LieDomain,fderiv ℝ (physicalLocalAction S B f gamma) 0 (0,p)=0)
    (hH:∀ p:LieDomain,hessian (physicalLocalAction S B f gamma) v (0,p)=0) :
    deriv (fun t:ℝ=>(deriv (actualCP1Wedge S B f gamma e (t • v) w) 0).im) 0=0 := by
  let F:=physicalLocalAction S B f gamma
  let ω:=transport (S.atlas e).P w
  let P:=actualCP1MovingPath e v ω
  have hF:=physicalLocalAction_smooth S B f gamma one
  have hP:ContDiffAt ℝ 2 P 0:=actual_cp1_moving_smooth e v ω
  have h0 (t:ℝ):P (t,0)=t • v:=by
    simp [P,actualCP1MovingPath,cp1Probe,projectiveProbe] <;> rfl
  have hB (t s:ℝ):(P (t,s)).1=t • v.1:=by
    simp [P,actualCP1MovingPath,cp1Probe]
  have H:=moving_probe_mixed_zero hF v hbase hH hP h0 hB
  have he(t:ℝ):deriv (actualCP1Wedge S B f gamma e (t•v) w) 0=
      deriv (fun s=>F (P (t,s))) 0 := by
    let q:FullLocalDomain:=t•v
    let z:ℝ→ℂ:=fun s=>(q.2.2 e+(s:ℂ)*ω.2)/(1+(s:ℂ)*ω.1)
    have hPath(s:ℝ):P (t,s)=q+cp1Probe e (z s-q.2.2 e) := by
      simp [P,actualCP1MovingPath,q,z,Complex.real_smul]
    have hLine:(fun s=>F (P (t,s)))=
        (fun s=>physicalLocalWedge S B f gamma e (q+cp1Probe e (z s-q.2.2 e))+
          ∑ i∈Finset.univ.erase e,physicalLocalWedge S B f gamma i q) := by
      funext s
      rw [hPath]
      exact cp1_full_action_eq S B f gamma e q _
    rw [hLine,deriv_add_const]
    exact (cp1_changed_wedge S B f gamma e q w).deriv_eq
  have he' : (fun t:ℝ=>(deriv (actualCP1Wedge S B f gamma e (t • v) w) 0).im)=
      (fun t:ℝ=>(deriv (fun s=>F (P (t,s))) 0).im):=funext (fun t=>congrArg Complex.im (he t))
  rw [he']
  exact H

#print axioms actual_cp1_moving_smooth
#print axioms actual_cp1_mixed_zero
end
end LQG.Continuum.EPRLNativeFullChart
