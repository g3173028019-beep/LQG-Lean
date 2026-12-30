import LQG.Phenomenology.BianchiContractingBranch
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A two-ended anisotropic orbit and a positive minimum of its volume
The large negative-time end is the zero-holonomy, zero-Hubble end.
The positive-time end is the nonclassical de Sitter vacuum. Coercivity
at both ends gives an attained positive volume minimum at finite proper
time, where the actual volume expansion vanishes. Uniqueness of the
minimum, strict acceleration there, and a monotone directional scale
factor are not asserted.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

theorem minimum_volume (M : Model) (p : ℝ) (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t)
    (hminus : Tendsto (fun t=>chartVolume (u t)) atBot atTop)
    (hplus : Tendsto (fun t=>chartVolume (u t)) atTop atTop) :
    ∃t,0<chartVolume (u t) ∧ (∀s,chartVolume (u t)≤chartVolume (u s)) ∧
      logVRate M (u t) (z t)=0 := by
  let V:=fun t=>chartVolume (u t)
  have hd t : HasDerivAt V (V t *logVRate M (u t) (z t)) t:=
    volume_along (h t).u0 (h t).u1 (h t).u2
  have hc : Continuous V:=continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  have hLim: Tendsto V (cocompact ℝ) atTop:=by rw [cocompact_eq_atBot_atTop];exact hminus.sup hplus
  obtain ⟨t,ht⟩:=hc.exists_forall_le hLim
  have hlocal : IsLocalMin V t:=Eventually.of_forall ht
  have hz : V t *logVRate M (u t) (z t)=0:=(hd t).deriv.symm.trans hlocal.deriv_eq_zero
  exact ⟨t,exp_pos _,ht,(mul_eq_zero.mp hz).resolve_left (exp_pos _).ne'⟩

theorem asymmetric_bounce_realized (M : Model) (hg : M.γ=19/80) {p B : ℝ} (hp : p≠0)
    (hl : plusPhase M<B) (hr : B<0) (w : Vec) (h0 : w 0+w 1+w 2=0)
    (hgap : 0<stiffnessGap M (w 0) (w 1) (w 2)) :
    ∃ (s : ℝ) (u z : ℝ→Vec), 0<s ∧ (∀i,phaseTrip M (u 0) (z 0) i=B+s*w i) ∧
      (∀t,CanonicalAt M (energy p) u z t) ∧
      (∃t,0<chartVolume (u t) ∧ (∀r,chartVolume (u t)≤chartVolume (u r)) ∧ logVRate M (u t) (z t)=0) ∧
      Tendsto (fun t=>chartVolume (u t)) atBot atTop ∧ Tendsto (fun t=>chartVolume (u t)) atTop atTop ∧
      (∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0)) ∧
      (∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 (plusPhase M))) ∧
      (let H:=fun t=>hubbleDir M (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1)
        (phaseTrip M (u t) (z t) 2); Tendsto H atBot (𝓝 0) ∧ Tendsto H atTop (𝓝 (1/(M.lam*A M)))) := by
  obtain ⟨s,v,hs,hH,hB,hρ,hph⟩:=initial_data_realized M hg hp hl hr w h0 hgap
  have he:=normalized_shear hp hs w h0 hρ hph
  obtain ⟨u,z,hinit,h⟩:=global_CanonicalAt M p v hH
  obtain rfl:=hinit.symm
  have ha:classicalShearFraction M.γ (amplitude M p (z 0))<threshold M.γ:=by
    apply (fraction_iff_drift _ _).mpr;rw [he];unfold stiffnessGap at hgap;linarith
  have hl' : plusPhase M<phaseMean M (u 0) (z 0):=by rwa [hB]
  have hr' : phaseMean M (u 0) (z 0)<0:=by rwa [hB]
  obtain ⟨vm,bm,hm⟩:=past_classical_vacuum M hg hp u z h 0 hl' hr' ha
  obtain ⟨vp,bp,hp'⟩:=future_deSitter M hg hp u z h 0 ((plus_root_data M).1.trans hl') hr' ha
  exact ⟨s,u,z,hs,hph,h,minimum_volume M p u z h vm vp,vm,vp,bm,bp,hm,hp'⟩

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.asymmetric_bounce_realized
