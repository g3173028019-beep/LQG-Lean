import LQG.Phenomenology.BianchiCompleteFlow

/-! # The opposite proper-time end of the sufficient Bianchi basin
From the true enclosed positive-density sheet one cannot cross either
vacuum phase. Reverse the clock in a dissipative comparison (not in
the definition of the physical Hamiltonian). Past density and directional
phases tend to zero; this distinguishes the classical low-curvature end
from the nonzero future de Sitter Hubble limit.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 LQG.Phenomenology.Dissipation
open Real Set Filter
open scoped Topology
noncomputable section

theorem basin_diagonal_positive (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp:p≠0)
    (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    (ha : classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) (t : ℝ) :
    let B:=phaseMean M (u t) (z t); 0<W M B B B := by
  let b:=phaseTrip M (u t) (z t)
  let B:=phaseMean M (u t) (z t)
  let V:=chartVolume (u t)
  let r:=stiff M p V
  let a:=amplitude M p (z t₀)
  have hgap: Lr M.γ*a^2<2:=(fraction_iff_drift _ _).mp ha
  have hρ : 0<r:=stiff_pos M (exp_pos _) hp
  have hS:=conserved_amplitude M hp u z h t₀ t
  change (b 0-B)^2+(b 1-B)^2+(b 2-B)^2=a^2*r at hS
  have hI:=integrated_hamiltonian_bound M hg B (b 0-B) (b 1-B) (b 2-B) (phase_tracefree M _ _)
  rw [add_sub_cancel,add_sub_cancel,add_sub_cancel,hS] at hI
  have hSh:=constraint_shell M (show 0<V from exp_pos _) (h t).shell
  rw [density_match] at hSh
  change r=W M (b 0) (b 1) (b 2) at hSh
  change 0<W M B B B
  rw [←hSh] at hI
  nlinarith [mul_pos (sub_pos.mpr hgap) hρ]

theorem reversed_dissipation (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp:p≠0)
    (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    (hini : phaseMean M (u t₀) (z t₀)<0)
    (ha : classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) :
    ∃b, b≤0 ∧ (∀s, phaseMean M (u s) (z s)≤b) ∧
      Tendsto (fun t=>phaseMean M (u (-t)) (z (-t))) atTop (𝓝 b) ∧
      Tendsto (fun t=>stiff M p (chartVolume (u (-t)))) atTop (𝓝 0) := by
  let B:=fun t=>phaseMean M (u t) (z t)
  let r:=fun t=>stiff M p (chartVolume (u t))
  let c:=driftScale M*(2-Lr M.γ*(amplitude M p (z t₀))^2)
  let S:=fun t=>-(B (-t))
  let R:=fun t=>r (-t)
  have dB : Differentiable ℝ B :=fun t=>(phase_along (h t)).differentiableAt
  have dS (s) : HasDerivAt S (deriv B (-s)) s := by
    simpa [S,Function.comp_def,Pi.neg_def] using (((dB (-s)).hasDerivAt.comp s (hasDerivAt_id s).neg).neg)
  have hpos (s) : B s≠0:=by
    intro he
    have hw:=basin_diagonal_positive M hg hp u z h t₀ ha s
    change 0<W M (B s) (B s) (B s) at hw
    simpa only [he,W_isotropic,Real.sin_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,lt_self_iff_false] using hw
  have hcap (s) : 0≤S s:=by
    have hposB:=remains_above (B:=fun t=>-B t) (a:=0) dB.continuous.neg (by change 0< -(B t₀);linarith)
      (fun t h'=>hpos t (by linarith))
    exact (hposB (-s)).le
  have hD (t) := actual_threshold_drift M hg hp u z h t₀ t ha
  have hr (s):0<R s:=stiff_pos M (exp_pos _) hp
  have hL (s) : HasDerivAt (fun t=>log (R t)) (2*logVRate M (u (-s)) (z (-s))) s:=by
    simpa [R,r,Function.comp_def] using (log_density_rate M hp u z (-s) (h (-s))).comp s (hasDerivAt_id s).neg
  have hk:0≤logRhoBound M:=by unfold logRhoBound;positivity [M.γ_pos,M.lam_pos,Lpos M]
  obtain ⟨d,hd0,hd,hconv,hr0⟩:=positive_density_vanishes (B:=S) (r:=R) hk (hD t₀).1 hr
    (fun s=>(hL s).differentiableAt) (fun s=>by rw [(hL s).deriv];exact (abs_le.mp (uniform_expansion M _ _)).1)
    (fun s=>(dS s).differentiableAt) (fun s=>by rw [(dS s).deriv];exact (hD (-s)).2) hcap
  refine ⟨-d,by linarith,fun s=>?_,?_,hr0⟩
  · have he:=hd (-s);simp only [S,neg_neg] at he;linarith
  · simpa only [S,Pi.neg_apply,neg_neg] using hconv.neg

private theorem reversed_phase_limits (M : Model) (p : ℝ) (u z : ℝ→Vec)
    (h : ∀t,CanonicalAt M (energy p) u z t) {b : ℝ}
    (hc : Tendsto (fun t=>phaseMean M (u (-t)) (z (-t))) atTop (𝓝 b))
    (hv : Tendsto (fun t=>chartVolume (u (-t))) atTop atTop) (i : Fin 3) :
    Tendsto (fun t=>phaseTrip M (u (-t)) (z (-t)) i) atTop (𝓝 b) := by
  have he (t : ℝ) : phaseTrip M (u (-t)) (z (-t)) i=phaseMean M (u (-t)) (z (-t))+
      M.lam*(z 0 i-HamiltonFlow.center (z 0))/chartVolume (u (-t)):=by
    rw [←unchanged_centered_charge M (energy p) u z h i 0 (-t),mean_as_ratio]
    unfold phaseTrip holonomyPhase;ring
  simp_rw [he]
  simpa only [add_zero] using hc.add (hv.const_div_atTop _)

theorem past_classical_vacuum (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp:p≠0)
    (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    (hl : plusPhase M<phaseMean M (u t₀) (z t₀)) (hr : phaseMean M (u t₀) (z t₀)<0)
    (ha : classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) :
    Tendsto (fun t=>chartVolume (u t)) atBot atTop ∧
      (∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0)) ∧
      Tendsto (fun t=>hubbleDir M (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1)
        (phaseTrip M (u t) (z t) 2)) atBot (𝓝 0) := by
  obtain ⟨b,hb0,hb,hc,hr0⟩:=reversed_dissipation M hg hp u z h t₀ hr ha
  have hv:=volume_escapes M hp (fun t=>exp_pos _) hr0
  have hx:=reversed_phase_limits M p u z h hc hv
  let w : ℝ×ℝ×ℝ→ℝ:=fun a=>W M a.1 a.2.1 a.2.2
  have hw : Continuous w:=by unfold w W F pairTerm;fun_prop
  have hwlim:= (hw.tendsto (b,b,b)).comp ((hx 0).prodMk_nhds ((hx 1).prodMk_nhds (hx 2)))
  have he (t : ℝ) : W M (phaseTrip M (u (-t)) (z (-t)) 0) (phaseTrip M (u (-t)) (z (-t)) 1)
      (phaseTrip M (u (-t)) (z (-t)) 2)=stiff M p (chartVolume (u (-t))):=by
    have hs:=constraint_shell M (show 0<chartVolume (u (-t)) from exp_pos _) (h (-t)).shell
    rw [density_match] at hs;exact hs.symm
  change Tendsto (fun t=>W M _ _ _) atTop (𝓝 (W M b b b)) at hwlim
  simp_rw [he] at hwlim
  have hW:=tendsto_nhds_unique hwlim hr0
  have hz:b=0:=by
    by_contra hne
    have hpW:=positive_isotropic_band M (hl.trans_le (hb t₀)) (lt_of_le_of_ne hb0 hne)
    linarith
  subst b
  have toPast {g : ℝ→ℝ} {l : Filter ℝ} (hg : Tendsto (fun s=>g (-s)) atTop l) :
      Tendsto g atBot l:=by
    simpa only [Function.comp_def,neg_neg] using hg.comp tendsto_neg_atBot_atTop
  refine ⟨toPast (g:=fun t=>chartVolume (u t)) hv,fun i=>toPast (g:=fun t=>phaseTrip M (u t) (z t) i) (hx i),
    toPast (g:=fun t=>hubbleDir M (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1) (phaseTrip M (u t) (z t) 2)) ?_⟩
  simpa [hubblePhase] using hubble_limit M (hx 0) (hx 1) (hx 2)

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.past_classical_vacuum
