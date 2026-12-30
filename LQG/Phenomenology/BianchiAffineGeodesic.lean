import LQG.Phenomenology.BianchiCompleteCausalProbe
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Complete curves, not just estimates of parameter length
Invert each strictly increasing affine clock and integrate the spatial
Killing momenta. Both second-order affine geodesic equations and the
Lorentzian mass shell hold on the entire parameter line. -/
namespace LQG.Phenomenology.AxisOptics
open Real Set Filter
open scoped Topology Interval BigOperators
noncomputable section

theorem inverse_clock_curve {e:ℝ→ℝ}(hc:Continuous e)(he:∀t,0<e t)
    (hm:StrictMono (affineClock e))(hs:Function.Surjective (affineClock e)):
    ∃T:ℝ≃oℝ,(∀s,affineClock e (T s)=s) ∧ ∀s,HasDerivAt (T:ℝ→ℝ) (e (T s)) s:=by
  let a:=StrictMono.orderIsoOfSurjective (affineClock e) hm hs
  refine ⟨a.symm,fun s=>a.apply_symm_apply s,fun s=>?_⟩
  have hd:=HasDerivAt.of_local_left_inverse a.symm.continuous.continuousAt (affine_deriv hc he (a.symm s))
      (inv_ne_zero (he _).ne') (Eventually.of_forall fun b=>a.apply_symm_apply b)
  simpa only [inv_inv] using hd

def position (m:ℝ)(k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(i:Fin 3)(t:ℝ):ℝ:=
  ∫r in (0:ℝ)..t,spatialVelocity k f i r/flight m k f r

theorem spatial_force (k:Fin 3→ℝ)(f F:Fin 3→ℝ→ℝ)(df:∀i t,HasDerivAt (f i) (F i t) t)(i:Fin 3)(t:ℝ):
    HasDerivAt (spatialVelocity k f i) (-(2*F i t)*spatialVelocity k f i t) t:=by
  convert! (((inv_deriv (df i) t).pow 2).const_mul (k i)) using 1
  unfold spatialVelocity;ring

/-- Affine equations for every spatial Killing momentum, including skew light rays. -/
theorem metric_geodesic {m:ℝ}{k:Fin 3→ℝ}(hz:active m k)(f F:Fin 3→ℝ→ℝ)(df:∀i t,HasDerivAt (f i) (F i t) t)
    (hm:StrictMono (affineClock (flight m k f)))(hs:Function.Surjective (affineClock (flight m k f))):
    ∃(T:ℝ≃oℝ)(X:Fin 3→ℝ→ℝ), (∀s,affineClock (flight m k f) (T s)=s) ∧
    (∀s,HasDerivAt (T:ℝ→ℝ) (flight m k f (T s)) s) ∧
    (∀i s,HasDerivAt (X i) (spatialVelocity k f i (T s)) s) ∧
    (∀s,HasDerivAt (fun r=>flight m k f (T r)) (-forceTerm k f F (T s)) s) ∧
    (∀i s,HasDerivAt (fun r=>spatialVelocity k f i (T r))
      (-(2*F i (T s))*flight m k f (T s)*spatialVelocity k f i (T s)) s) ∧
    (∀s,-(flight m k f (T s))^2+∑i,(rexp (f i (T s))*spatialVelocity k f i (T s))^2= -m^2):=by
  have pos (t:ℝ):0<flight m k f t:=sqrt_pos.mpr (flight_sq_positive hz _ t)
  have de:=temporal_force hz f F df
  have ce:=continuous_iff_continuousAt.mpr fun t=>(de t).continuousAt
  obtain ⟨T,hT,dT⟩:=inverse_clock_curve ce pos hm hs
  refine ⟨T,fun i r=>position m k f i (T r),hT,dT,?_,?_,?_,fun s=>causal_shell m k f (T s)⟩
  · intro i s
    have cv:=continuous_iff_continuousAt.mpr fun t=>(spatial_force k f F df i t).continuousAt
    have ci:=cv.div ce (fun t=>(pos t).ne')
    have hi:=intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable 0 (T s))
      ci.aestronglyMeasurable.stronglyMeasurableAtFilter ci.continuousAt
    apply (hi.comp s (dT s)).congr_deriv
    change spatialVelocity k f i (T s)/flight m k f (T s)*flight m k f (T s)=_
    exact div_mul_cancel₀ _ (pos _).ne'
  · intro s;apply ((de (T s)).comp s (dT s)).congr_deriv
    exact div_mul_cancel₀ _ (pos _).ne'
  · intro i s;apply ((spatial_force k f F df i (T s)).comp s (dT s)).congr_deriv
    ring

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.metric_geodesic
