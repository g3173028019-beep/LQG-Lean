import LQG.Phenomenology.BianchiFiniteWindow
import LQG.Phenomenology.BianchiBasinInitialData
import LQG.Phenomenology.DecemberCanonicalBasin
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! # Actual complete evolution through every low-shear point
Arbitrarily long finite proper-time solutions glue by ODE uniqueness.
Conservation gives the physical constraint at all times. Combining this
result with the previously conditional sufficient-basin argument removes
its entire-trajectory premise: the anisotropic data are constructed and
their future de Sitter limits are derived, not postulated.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Manifold Topology
noncomputable section

theorem complete_flow (M : Model) (p : ℝ) (v : Chart) :
    ∃! f : ℝ→Chart, f 0=v ∧ ∀t,HasDerivAt f (drift M p (f t)) t := by
  let X : (v : Chart)→TangentSpace 𝓘(ℝ,Chart) v:=drift M p
  have hX := (contMDiff_vectorSpace_iff_contDiff (V:=X)).mpr (smooth_drift M p)
  have hloc (a : ℝ) : ∃ f : ℝ→Chart, f 0=v ∧ IsMIntegralCurveOn f X (Ioo (-a) a) := by
    by_cases ha:0<a
    · obtain ⟨f,hf,hd⟩:=physical_window M p v ha
      exact ⟨f,hf,fun t ht=>(hd t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt⟩
    · exact ⟨fun _=>v,rfl,fun t ht=>False.elim (by linarith [ht.1,ht.2])⟩
  obtain ⟨f,hf,hd⟩:=(exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo hX v).mpr hloc
  refine ⟨f,⟨hf,fun t=>(hasDerivAt_iff_hasFDerivAt).mpr (hd t).hasFDerivAt⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hX (γ:=g) (γ':=f) (t₀:=0) _ hd (hg.trans hf.symm)
  exact fun t=>(hg' t).hasFDerivAt.hasMFDerivAt

theorem global_CanonicalAt (M : Model) (p : ℝ) (v : Chart) (hH:H M p v=0) :
    ∃u z : ℝ→Vec, (u 0,z 0)=v ∧ ∀t,CanonicalAt M (energy p) u z t := by
  obtain ⟨f,⟨hf,hd⟩,_⟩:=complete_flow M p v
  have hh:=fun t=>H_along (hd t)
  have hC (t : ℝ) : H M p (f t)=0:=by
    have h:=is_const_of_deriv_eq_zero (fun t=>(hh t).differentiableAt) (fun t=>(hh t).deriv) t 0
    simpa only [Function.comp_apply,hf,hH] using h
  refine ⟨fun t=>(f t).1,fun t=>(f t).2,hf,?_⟩
  intro t
  have hx i:=hasDerivAt_pi.mp (hd t).fst i
  have hz i:=hasDerivAt_pi.mp (hd t).snd i
  exact ⟨(hx 0).congr_deriv (drift_coords M p (f t) 0).1,(hx 1).congr_deriv (drift_coords M p (f t) 1).1,
    (hx 2).congr_deriv (drift_coords M p (f t) 2).1,fun i=>(hz i).congr_deriv (drift_coords M p (f t) i).2,hC t⟩

theorem occupied_deSitter_basin (M : Model) (hg : M.γ=19/80) {p B : ℝ} (hp : p≠0)
    (hl : plusPhase M<B) (hr : B<0) (w : Vec) (h0 : w 0+w 1+w 2=0)
    (hgap : 0<stiffnessGap M (w 0) (w 1) (w 2)) :
    ∃ (s : ℝ) (u z : ℝ→Vec),0<s ∧ phaseMean M (u 0) (z 0)=B ∧
      (∀i,phaseTrip M (u 0) (z 0) i=B+s*w i) ∧
      (∀t,CanonicalAt M (energy p) u z t) ∧
      Tendsto (fun t=>chartVolume (u t)) atTop atTop ∧
      (∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 (plusPhase M))) ∧
      Tendsto (fun t=>hubbleDir M (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1)
        (phaseTrip M (u t) (z t) 2)) atTop (𝓝 (1/(M.lam*A M))) := by
  obtain ⟨s,v,hs,hH,hB,hρ,hph⟩:=initial_data_realized M hg hp hl hr w h0 hgap
  have ha:=normalized_shear hp hs w h0 hρ hph
  obtain ⟨u,z,hinit,h⟩:=global_CanonicalAt M p v hH
  obtain rfl:=hinit.symm
  refine ⟨s,u,z,hs,hB,hph,h,future_deSitter M hg hp u z h 0 ?_ ?_ ?_⟩
  · rw [hB];exact (plus_root_data M).1.trans hl
  · rwa [hB]
  · apply (fraction_iff_drift _ _).mpr
    rw [ha];unfold stiffnessGap at hgap;linarith

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.complete_flow
#print axioms LQG.Phenomenology.CanonicalLife.occupied_deSitter_basin
