import LQG.Kinematics.KSActuallyPinchingTorus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
/-! Ordinary real pinned bridge: actual phase integral on the
normalised torus and arbitrarily large real oscillation when both
smooth sections approach the pinched triad in the C-infinity topology. -/
noncomputable section
namespace LQG.Kinematics.KS.Pinch.RealTorus
open Real Filter Topology
theorem torus_phase (t:ℝ):
 (2*π)⁻¹*(∫x in 0..(2*π),(2+sin x)*(-t*sin x))= -t/2:=by
 have fn:(fun x:ℝ=>(2+sin x)*(-t*sin x))=(fun x=> -t*(2*sin x+sin x^2)):=
  funext (fun x=>by ring)
 rw [fn,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
     intervalIntegral.integral_const_mul,integral_sin,integral_sin_sq]
 · simp [sin_two_pi,cos_two_pi];field_simp [Real.pi_ne_zero];ring
 · apply Continuous.intervalIntegrable;fun_prop
 · apply Continuous.intervalIntegrable;fun_prop
/-- For any locally convex smooth-section topology it suffices that
addition and scalar multiplication be continuous. Each branch is a
fixed profile times h, after the physical gauge parameter t is fixed. -/
theorem nearby {Z:Type*}[TopologicalSpace Z][AddCommGroup Z][IsTopologicalAddGroup Z]
 [Module ℝ Z][ContinuousSMul ℝ Z] (z Y Yt:Z)(U:Set Z)(hU:U∈𝓝 z):
 ∀ᶠ h:ℝ in 𝓝[>] 0,z+h • Y∈U ∧ z+h • Yt∈U:=by
 have first:Continuous (fun h:ℝ=>z+h • Y):=by fun_prop
 have second:Continuous (fun h:ℝ=>z+h • Yt):=by fun_prop
 have x:Tendsto (fun h:ℝ=>z+h • Y) (𝓝[>] 0) (𝓝 z):=by
  simpa using ((first.tendsto 0).mono_left nhdsWithin_le_nhds)
 have y:Tendsto (fun h:ℝ=>z+h • Yt) (𝓝[>] 0) (𝓝 z):=by
  simpa using ((second.tendsto 0).mono_left nhdsWithin_le_nhds)
 exact (x.eventually hU).and (y.eventually hU)
theorem unbounded_oscillation {Z:Type*}[TopologicalSpace Z][AddCommGroup Z][IsTopologicalAddGroup Z]
 [Module ℝ Z][ContinuousSMul ℝ Z] (z Y:Z)(rot:ℝ→Z)(U:Set Z)(hU:U∈𝓝 z)
 (H:Z→ℝ)(primitive:∀h>0,∀t:ℝ,H (z+h • rot t)-H (z+h • Y)= -t/2)
 (K:ℝ) : ∃h>0,∃t:ℝ,z+h • Y∈U ∧ z+h • rot t∈U ∧ K<|H (z+h • rot t)-H (z+h • Y)|:=by
 let t:=2*(|K|+1)
 have zt:=nearby z Y (rot t) U hU
 have po:∀ᶠ h:ℝ in 𝓝[>] 0,0<h:=self_mem_nhdsWithin
 obtain ⟨h,hp,h1,h2⟩:=(po.and zt).exists
 refine ⟨h,hp,t,h1,h2,?_⟩
 rw [primitive h hp t];dsimp [t];rw [abs_of_nonpos (by positivity : -(2*(|K|+1))/2≤0)]
 linarith [le_abs_self K]
#print axioms torus_phase
#print axioms unbounded_oscillation
end LQG.Kinematics.KS.Pinch.RealTorus
