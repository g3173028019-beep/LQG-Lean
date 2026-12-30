import LQG.SpinFoam.TrueNodeOrbital
import LQG.SpinFoam.ClosedPauliSum

/-! Actual zero first Fréchet derivative of the coupled 44-variable
chart action, from projective stationarity, maximality and the compact
and boost closure equations. No gradient hypothesis is postulated. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Filter Finset
open scoped Topology BigOperators
noncomputable section
variable (S:CriticalConfiguration)
def nodeCov(v:LieDomain)(i:Tet):Fin 3→ℂ:=groupComp (S.D.frame i) (velocity v i)
def rayCurve(e:Face)(v:LieDomain):ℝ→Spinor:=cutRay (S.atlas e).P (v.2 e)
theorem ray_initial(e:Face)(v:LieDomain):S.rayCurve e v 0=S.ray e 0:=by
  have d:=S.ray_line e v 0;simp only [zero_smul] at d;exact d.symm
theorem scale_alignment{a b:Spinor}{c:ℂ}(cn:c≠0)(h:∃d,b=scale d a):∃d,b=scale d (scale c a):=by
  obtain ⟨d,rfl⟩:=h;refine ⟨d/c,?_⟩;apply Prod.ext <;>simp [scale,div_mul_eq_mul_div,←mul_assoc,cn]
theorem wedge_first(p:Face→ℝ)(e:Face)(v:LieDomain):
   let k:=fun t:ℝ=>S.K p e (t • v)
   HasDerivAt k (k 0*(I*(spinPhaseSlope (S.D.twoSpin e) (p e) (-readPair S.D (S.nodeCov v) e):ℝ))) 0:=by
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (S.positive e).ne'
  obtain ⟨c,cn,eq⟩:=S.same_ray e
  let z:=S.rayCurve e v
  let q:=cutProbe (S.atlas e).P (v.2 e)
  have cr:z 0=scale c (S.D.z e):=(S.ray_initial e v).trans eq
  have nz:z 0≠(0,0):=by
    have nz':0<sizeSq (z 0):=by rw [cr,sizeSq_scale];exact mul_pos (normSq_pos.mpr cn) (sizeSq_pos (S.D.nonzero e))
    intro b;rw [b] at nz';simp [sizeSq] at nz' 
  have dz:HasDerivAt z q 0:=cut_tangent _ _
  obtain ⟨left,right⟩:=(faceRatio_saturated S.D e).mp (S.saturates e)
  let X:=S.D.frame e.1.1;let Y:=S.D.frame e.1.2
  have a:∃r,S.D.front e=scale r (transport X (z 0)):=by rw [cr,transport_scale];exact scale_alignment cn left
  have b:∃r,antipode (S.D.back e)=scale r (transport Y (z 0)):=by rw [cr,transport_scale];exact scale_alignment cn right
  have sp:tangentGap X Y (z 0) q=0:=by rw [cr,projective_gap_rescale _ _ _ _ cn,S.angular e q,mul_zero]
  have d:=native_wedge_first n (p e) X Y (velocity v e.1.1) (velocity v e.1.2) (velocity_trace ..) (velocity_trace ..)
     (S.D.unitFront e) (S.D.unitBack e) dz nz a b sp
  let actual:=fun t:ℝ=>coherentKernel (n+1) (p e) (movingEnd X (velocity v e.1.1) z t) (movingEnd Y (velocity v e.1.2) z t) (S.D.front e) (S.D.back e)
  have same(t:ℝ):S.K p e (t • v)=actual t:=by unfold K actual;rw [S.run_line,hn];rfl
  dsimp only;rw [hn];simp only [same];exact d
theorem face_gradient(p:Face→ℝ)(e:Face)(v:LieDomain):
    fderiv ℝ (S.logK p e) 0 v=I*(spinPhaseSlope (S.D.twoSpin e) (p e) (-readPair S.D (S.nodeCov v) e):ℝ):=by
  let k:=fun t:ℝ=>S.K p e (t • v)
  have dk:=S.wedge_first p e v
  have k0:k 0=S.K p e 0:=by simp [k]
  have ne:=S.reference_nz p e
  have hd:deriv (fun t:ℝ=>Complex.log (k t/S.K p e 0)) 0=deriv k 0/k 0:=
     normalized_log_slope dk.differentiableAt ne (by rw [k0,div_self ne];exact one_mem_slitPlane)
  rw [dk.deriv] at hd
  have nz:k 0≠0:=k0 ▸ ne
  have F:=slope_readout ((S.log_smooth p e).differentiableAt (by decide)) v
  simp only [zero_add] at F;rw [←F]
  change deriv (fun t:ℝ=>Complex.log (k t/S.K p e 0)) 0=_
  rw [hd];change k 0*_/k 0=_;field_simp
theorem action_gradient_zero(p:Face→ℝ)(h:StationaryData p S.D):fderiv ℝ (S.action p) 0=0:=by
  apply ContinuousLinearMap.ext;intro v
  have F:HasFDerivAt (S.action p) (∑e,fderiv ℝ (S.logK p e) 0) 0:=
     HasFDerivAt.fun_sum (u:=univ) (fun e _=>((S.log_smooth p e).differentiableAt (by decide)).hasFDerivAt)
  rw [F.fderiv];change (∑e,fderiv ℝ (S.logK p e) 0) v=0
  simp [S.face_gradient,←mul_sum,←ofReal_sum,stationarity_contraction S.D p h]
#print axioms face_gradient
#print axioms action_gradient_zero
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
