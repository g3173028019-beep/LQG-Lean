import LQG.Phenomenology.BianchiShearTransfer
import LQG.Phenomenology.AsymptoticTriadRatio

/-! # Future spatial metric shape in the effective anisotropic basin
The three directional scale ratios actually settle to positive constants.
For every cyclic pair i,j the first *fractional* residual is fixed by
the conserved charge difference:

 V [ (a_i/a_j)/r∞ − 1 ] → −(z_i−z_j)d / (3γHΛ),

where d is the previously differentiated anisotropy response. This is
stronger than H_i−H_j→0 alone; no convergence assumption on individual
scale ratios nor fit for the volume-time normalization is used.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def axisSucc : Fin 3→Fin 3:= ![1,2,0]
def metricRatio (u:Vec) (i:Fin 3):=exp (u (axisSucc i)-u i)
def expansionRateΛ (M:Model):=3*(1/(M.lam*A M))
def phaseH (M:Model) (u z:Vec) (i:Fin 3):=hubbleDir M (phaseTrip M u z i)
    (phaseTrip M u z (axisSucc i)) (phaseTrip M u z (axisSucc (axisSucc i)))

theorem cycle_three (i:Fin 3):axisSucc (axisSucc (axisSucc i))=i:=by fin_cases i <;> rfl

theorem ratio_velocity {M:Model} {p:ℝ} {u z:ℝ→Vec} {t:ℝ}
    (h:CanonicalAt M (energy p) u z t) (i:Fin 3) :
    HasDerivAt (fun s=>u s (axisSucc i)-u s i)
      (phaseH M (u t) (z t) i-phaseH M (u t) (z t) (axisSucc i)) t:=by
  fin_cases i
  · apply (h.u1.sub h.u0).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring
  · apply (h.u2.sub h.u1).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring
  · apply (h.u0.sub h.u2).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring

theorem phase_sum (M:Model) (u z:Vec):
    phaseH M u z 0+phaseH M u z 1+phaseH M u z 2=logVRate M u z:=by
  unfold phaseH logVRate hubbleDir;dsimp [axisSucc];ring

theorem future_shape {M:Model} {p:ℝ} (u z:ℝ→Vec) (h:∀t,CanonicalAt M (energy p) u z t)
    (t₀:ℝ) (hV:Tendsto (fun t=>chartVolume (u t)) atTop atTop)
    (hb:∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atTop (𝓝 (plusPhase M))) (i:Fin 3):
    ∃r:ℝ,0<r ∧ Tendsto (fun t=>metricRatio (u t) i) atTop (𝓝 r) ∧
      Tendsto (fun t=>chartVolume (u t)*(metricRatio (u t) i/r-1)) atTop
        (𝓝 (-((z t₀ i-z t₀ (axisSucc i))*attenuation M/M.γ)/expansionRateΛ M)):=by
  let V:=fun t=>chartVolume (u t)
  let E:=fun t=>logVRate M (u t) (z t)
  let H:=fun i t=>phaseH M (u t) (z t) i
  have hθ:0<expansionRateΛ M:=by unfold expansionRateΛ;positivity [M.lam_pos,A_pos M]
  have hi n:Tendsto (H n) atTop (𝓝 (1/(M.lam*A M))):=by
    rw [←signed_deSitter_hubble]
    exact hubble_limit M (hb n) (hb (axisSucc n)) (hb (axisSucc (axisSucc n)))
  have hE : Tendsto E atTop (𝓝 (expansionRateΛ M)):=by
    have hh:=((hi 0).add (hi 1)).add (hi 2)
    rw [show 1/(M.lam*A M)+1/(M.lam*A M)+1/(M.lam*A M)=expansionRateΛ M by unfold expansionRateΛ;ring] at hh
    exact hh.congr (fun t=>phase_sum ..)
  have hQ:=scaled_gap_limit M (hb i) (hb (axisSucc i)) (hb (axisSucc (axisSucc i)))
    (charge_gap_normalized M u z h t₀ i (axisSucc i))
  rw [deSitter_slope,show M.lam*(z t₀ i-z t₀ (axisSucc i))*(attenuation M/(M.γ*M.lam))=
      (z t₀ i-z t₀ (axisSucc i))*attenuation M/M.γ by
    field_simp [M.γ_pos.ne',M.lam_pos.ne']] at hQ
  apply VolumeClock.expanding_shape (V:=fun t=>chartVolume (u t)) hθ (fun t=>exp_pos _)
    (fun t=>volume_along (h t).u0 (h t).u1 (h t).u2) (fun t=>ratio_velocity (h t) i) hV hE
  simpa only [phaseH,cycle_three,chartVolume] using hQ

/-- Initial-data version in the sufficient low-shear basin of arXiv:2604.08912v2. -/
theorem basin_future_metric (M:Model) (hg:M.γ=19/80) {p:ℝ} (hp:p≠0)
    (u z:ℝ→Vec) (h:∀t,CanonicalAt M (energy p) u z t) (t₀:ℝ)
    (hl:plusPhase M<phaseMean M (u t₀) (z t₀)) (hr:phaseMean M (u t₀) (z t₀)<0)
    (ha:classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) (i:Fin 3):
    ∃r:ℝ,0<r ∧ Tendsto (fun t=>metricRatio (u t) i) atTop (𝓝 r) ∧
      Tendsto (fun t=>chartVolume (u t)*(metricRatio (u t) i/r-1)) atTop
        (𝓝 (-((z t₀ i-z t₀ (axisSucc i))*attenuation M/M.γ)/expansionRateΛ M)):=by
  obtain ⟨v,b,_⟩:=future_deSitter M hg hp u z h t₀ ((plus_root_data M).1.trans hl) hr ha
  exact future_shape u z h t₀ v b i

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.basin_future_metric
