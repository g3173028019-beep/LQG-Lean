import LQG.Phenomenology.BianchiRateBounds
import LQG.Phenomenology.ProperTimeDissipation

/-! # Late proper-time fate in the sufficient December basin
Gan et al., arXiv:2604.08912v2 (2026-12-09), scalar Bianchi branch. The
conclusion is for entire solutions of the explicit canonical effective
equations with a nonzero massless momentum; completeness/existence of a
solution to these equations is separate. The IR data lie in the designated
contracting-phase strip. No probability measure or all-data claim enters.
-/
namespace LQG.Phenomenology.StiffCharge

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
open LQG.Phenomenology.December2026 LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.Dissipation Filter Topology
noncomputable section

theorem volume_escapes (M : Model) {p : ℝ} (hp : p≠0) {V : ℝ→ℝ} (hvp : ∀t,0<V t)
    (hr : Tendsto (fun t=>stiff M p (V t)) atTop (𝓝 0)) : Tendsto V atTop atTop := by
  let A:=p^2/(2*normDensity M)
  have ha : 0<A := div_pos (sq_pos_of_ne_zero hp) (mul_pos (by norm_num) (norm_pos M))
  have hh (t) : stiff M p (V t)=A/(V t)^2 := by unfold A stiff rho;ring
  apply tendsto_atTop.mpr
  intro x
  by_cases hx : 0<x
  · have hs : 0<A/x^2 := div_pos ha (sq_pos_of_pos hx)
    filter_upwards [hr (Iio_mem_nhds hs)] with t ht
    change stiff M p (V t)<A/x^2 at ht
    rw [hh,div_lt_div_iff₀ (sq_pos_of_pos (hvp t)) (sq_pos_of_pos hx)] at ht
    have hq : x^2 < (V t)^2 := lt_of_mul_lt_mul_left ht ha.le
    by_contra! h
    nlinarith [sq_nonneg (V t-x),mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg (hvp t).le hx.le)]
  · exact Eventually.of_forall (fun t=>(le_of_not_gt hx).trans (hvp t).le)

theorem decreasing_phase_limit (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp : p≠0)
    (u z : ℝ→Fin 3→ℝ) (h : ∀t, CanonicalAt M (energy p) u z t) (t0 : ℝ)
    (hi : -Real.pi/2<phaseMean M (u t0) (z t0))
    (ha : classicalShearFraction M.γ (amplitude M p (z t0))<threshold M.γ) :
    ∃ b, -Real.pi/2≤b ∧ (∀t,b≤phaseMean M (u t) (z t)) ∧
      Tendsto (fun t=>phaseMean M (u t) (z t)) atTop (𝓝 b) ∧
      Tendsto (fun t=>chartVolume (u t)) atTop atTop := by
  let B:=fun t=>phaseMean M (u t) (z t)
  let r:=fun t=>stiff M p (chartVolume (u t))
  let V:=fun t=>chartVolume (u t)
  let amp:=amplitude M p (z t0)
  let c:=driftScale M*(2-Lr M.γ*amp^2)
  have hpV (t) : 0<V t := Real.exp_pos _
  have hD (t) := actual_threshold_drift M hg hp u z h t0 t ha
  have hc : 0<c := (hD t0).1
  have hB : Differentiable ℝ B := fun t=>(phase_along (h t)).differentiableAt
  have hbar := remains_above hB.continuous hi (actual_forbidden_edge M hg hp u z h t0 · ha)
  have hK : 0≤logRhoBound M := by unfold logRhoBound;positivity [M.γ_pos,M.lam_pos,Lpos M]
  have hl : ∀t,-logRhoBound M ≤ deriv (fun s=>Real.log (r s)) t := by
    intro t
    rw [(log_density_rate M hp u z t (h t)).deriv]
    linarith [(le_abs_self (2*logVRate M (u t) (z t))).trans (uniform_expansion M (u t) (z t))]
  obtain ⟨b,bl,bu,bconv,rconv⟩ := positive_density_vanishes hK hc (fun t=>stiff_pos M (hpV t) hp)
    (fun t=>(log_density_rate M hp u z t (h t)).differentiableAt) hl hB (fun t=>(hD t).2)
    (fun t=>(hbar t).le)
  exact ⟨b,bl,bu,bconv,volume_escapes M hp hpV rconv⟩

theorem center_phase_limit (M : Model) (p : ℝ) (u z : ℝ→Fin 3→ℝ)
    (h : ∀t,CanonicalAt M (energy p) u z t) {b : ℝ}
    (hB : Tendsto (fun t=>phaseMean M (u t) (z t)) atTop (𝓝 b))
    (hV : Tendsto (fun t=>chartVolume (u t)) atTop atTop) (i : Fin 3) :
    Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 b) := by
  have hd (t : ℝ) : phaseTrip M (u t) (z t) i=phaseMean M (u t) (z t)+
      M.lam*(z 0 i-center (z 0))/chartVolume (u t) := by
    rw [←unchanged_centered_charge M (energy p) u z h i 0 t,mean_as_ratio]
    unfold phaseTrip holonomyPhase
    ring
  simp_rw [hd]
  simpa only [add_zero] using hB.add (hV.const_div_atTop _)

theorem hubble_diagonal (M : Model) (v : ℝ) : hubbleDir M v v v=hubblePhase M v := by
  have he : grad M v v v=2*Real.cos v*Real.sin v*
      (1-4*lorentz M*Real.cos v^2+4*lorentz M*Real.sin v^2) := by
    unfold grad pFirst pLast;ring
  have hs : Real.cos v^2=1-Real.sin v^2 := by linarith [Real.sin_sq_add_cos_sq v]
  unfold hubbleDir logTriadRate hubblePhase
  rw [he,hs]
  unfold lorentz A
  field_simp [M.lam_pos.ne',M.γ_pos.ne']
  ring

private theorem W_limit (M : Model) {X Y Z : ℝ→ℝ} {v : ℝ}
    (hx : Tendsto X atTop (𝓝 v)) (hy : Tendsto Y atTop (𝓝 v)) (hz : Tendsto Z atTop (𝓝 v)) :
    Tendsto (fun t=>W M (X t) (Y t) (Z t)) atTop (𝓝 (W M v v v)) := by
  have h : Continuous (fun a : ℝ×ℝ×ℝ=>W M a.1 a.2.1 a.2.2) := by unfold W F pairTerm;fun_prop
  have hprod := hx.prodMk_nhds (hy.prodMk_nhds hz)
  have hc := (h.tendsto (v,v,v)).comp hprod
  exact hc

private theorem first_cont {X Y Z : ℝ×ℝ×ℝ→ℝ} (M : Model) (hX : Continuous X) (hY : Continuous Y) (hZ : Continuous Z) :
    Continuous (fun t=>pFirst M (X t) (Y t) (Z t)) := by unfold pFirst;fun_prop
private theorem last_cont {X Y Z : ℝ×ℝ×ℝ→ℝ} (M : Model) (hX : Continuous X) (hY : Continuous Y) (hZ : Continuous Z) :
    Continuous (fun t=>pLast M (X t) (Y t) (Z t)) := by unfold pLast;fun_prop
private theorem rate_cont {X Y Z : ℝ×ℝ×ℝ→ℝ} (M : Model) (hX : Continuous X) (hY : Continuous Y) (hZ : Continuous Z) :
    Continuous (fun t=>logTriadRate M (X t) (Y t) (Z t)) :=
  continuous_const.mul (((first_cont M hX hY hZ).add (last_cont M hY hZ hX)).add (first_cont M hX hZ hY))

theorem hubble_limit (M : Model) {X Y Z : ℝ→ℝ} {v : ℝ}
    (hx : Tendsto X atTop (𝓝 v)) (hy : Tendsto Y atTop (𝓝 v)) (hz : Tendsto Z atTop (𝓝 v)) :
    Tendsto (fun t=>hubbleDir M (X t) (Y t) (Z t)) atTop (𝓝 (hubblePhase M v)) := by
  let x : ℝ×ℝ×ℝ→ℝ:=fun t=>t.1;let y : ℝ×ℝ×ℝ→ℝ:=fun t=>t.2.1;let z : ℝ×ℝ×ℝ→ℝ:=fun t=>t.2.2
  have hX : Continuous x:=continuous_fst;have hY : Continuous y:=continuous_fst.comp continuous_snd;have hZ : Continuous z:=continuous_snd.comp continuous_snd
  have h : Continuous (fun a : ℝ×ℝ×ℝ=>hubbleDir M a.1 a.2.1 a.2.2) :=
    (((rate_cont M hY hZ hX).add (rate_cont M hZ hX hY)).sub (rate_cont M hX hY hZ)).div_const 2
  rw [←hubble_diagonal]
  have hprod := hx.prodMk_nhds (hy.prodMk_nhds hz)
  have hc := (h.tendsto (v,v,v)).comp hprod
  exact hc

theorem shell_limit (M : Model) {p : ℝ} (u z : ℝ→Fin 3→ℝ)
    (sol : ∀t,CanonicalAt M (energy p) u z t) {b : ℝ}
    (hc : ∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 b))
    (vc : Tendsto (fun t=>chartVolume (u t)) atTop atTop) : W M b b b=0 := by
  let X:=fun t=>phaseTrip M (u t) (z t) 0;let Y:=fun t=>phaseTrip M (u t) (z t) 1;let Z:=fun t=>phaseTrip M (u t) (z t) 2
  have hu : Tendsto (fun t=>W M (X t) (Y t) (Z t)) atTop (𝓝 (W M b b b)) := W_limit M (hc 0) (hc 1) (hc 2)
  have he (t) : W M (X t) (Y t) (Z t)=(p^2/2/normDensity M)/(chartVolume (u t))^2 := by
    have hh : anisotropicConstraint M (X t) (Y t) (Z t) (chartVolume (u t)) (energy p (chartVolume (u t)))=0 := (sol t).shell
    have hpV : 0<chartVolume (u t) := Real.exp_pos _
    rw [←constraint_shell M hpV hh,density_match,rho]
    ring
  apply tendsto_nhds_unique hu
  simp_rw [he]
  have h := (vc.atTop_mul_atTop₀ vc).const_div_atTop (p^2/2/normDensity M)
  simpa only [pow_two] using h

theorem future_deSitter (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp : p≠0)
    (u z : ℝ→Fin 3→ℝ) (h : ∀t,CanonicalAt M (energy p) u z t) (t0 : ℝ)
    (hi : -Real.pi/2<phaseMean M (u t0) (z t0)) (hneg : phaseMean M (u t0) (z t0)<0)
    (ha : classicalShearFraction M.γ (amplitude M p (z t0))<threshold M.γ) :
    Tendsto (fun t=>chartVolume (u t)) atTop atTop ∧
    (∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 (plusPhase M))) ∧
    Tendsto (fun t=>hubbleDir M (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1)
      (phaseTrip M (u t) (z t) 2)) atTop (𝓝 (1/(M.lam*A M))) := by
  obtain ⟨b,bl,bu,bc,vc⟩ := decreasing_phase_limit M hg hp u z h t0 hi ha
  have hc := center_phase_limit M p u z h bc vc
  have hz := shell_limit M u z h hc vc
  have hb : -Real.pi/2<b := lt_of_le_of_ne bl (fun eq=>by
    rw [←eq,left_vacuum_value] at hz
    have hpγ : 0<4*M.γ^2*(1+M.γ^2) := by positivity [M.γ_pos]
    linarith)
  have hs := unique_open_strip_vacuum M hb ((bu t0).trans_lt hneg) hz
  subst b
  refine ⟨vc,hc,?_⟩
  rw [←signed_deSitter_hubble]
  exact hubble_limit M (hc 0) (hc 1) (hc 2)

end
end LQG.Phenomenology.StiffCharge

#print axioms LQG.Phenomenology.StiffCharge.future_deSitter
