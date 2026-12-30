import LQG.Phenomenology.IncomingKasnerRates
import LQG.Phenomenology.DivergingPhysicalClock

/-! # Proper-time classical geometry, not merely bᵢ,Hᵢ→0
The explicitly chosen incoming sheet of mLQC-I tends to the massless
Einstein–Kasner exponents. V/(-t), tHᵢ and log aᵢ/log(-t) have limits on
the same proper-time orbit. The scalar exponent in φ~κ log(-t) obeys
Σpᵢ=1 and Σpᵢ²+8πGκ²=1, in the normalization φ̇=pφ/V. Constant
scale-factor normalizations and leading multiplicative power-law
amplitudes are not inferred from a logarithmic exponent.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def contractionSpeed (M:Model) (p:ℝ) (Z:Vec):=3*incomingMean M p Z/M.γ
def kasnerIndex (M:Model) (p:ℝ) (Z:Vec) (i:Fin 3):= -(irCharge M p Z i)/(3*incomingMean M p Z)
def scalarIndex (M:Model) (p:ℝ) (Z:Vec):= -p/contractionSpeed M p Z
def logScale (u:Vec) (i:Fin 3):=(u 0+u 1+u 2)/2-u i

theorem mean_positive (M:Model) {p:ℝ} (hp:p≠0) (Z:Vec) : 0 < incomingMean M p Z:=by
  unfold incomingMean
  apply sqrt_pos.mpr
  positivity [pi_pos,M.G_pos,M.γ_pos,sq_pos_of_ne_zero hp,shape_nonneg Z]

theorem speed_pos (M:Model) {p:ℝ} (hp:p≠0) (Z:Vec) : 0<contractionSpeed M p Z:=by
  unfold contractionSpeed;positivity [mean_positive M hp Z,M.γ_pos]

theorem scale_derivative {M:Model} {p:ℝ} {u z:ℝ→Vec} {t:ℝ}
    (h:CanonicalAt M (energy p) u z t) (i:Fin 3):
    HasDerivAt (fun r=>logScale (u r) i) (phaseH M (u t) (z t) i) t:=by
  have hd:=((h.u0.add h.u1).add h.u2).div_const 2
  fin_cases i
  · apply (hd.sub h.u0).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring
  · apply (hd.sub h.u1).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring
  · apply (hd.sub h.u2).congr_deriv
    unfold phaseH hubbleDir;dsimp [axisSucc];ring

theorem log_past_clock {f F:ℝ→ℝ} {q:ℝ} (hf:∀t,HasDerivAt f (F t) t)
    (hr:Tendsto (fun t=>t*F t) atBot (𝓝 q)):
    Tendsto (fun t=>f t/log (-t)) atBot (𝓝 q):=by
  apply VolumeClock.diverging_past (G:=fun t=>1/t) hf _ _ (tendsto_log_atTop.comp tendsto_neg_atBot_atTop)
  · exact hr.congr (fun t=>by rw [div_div_eq_mul_div,div_one,mul_comm])
  · filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    have hh:=((hasDerivAt_id t).neg).log (show -t≠0 by linarith)
    apply hh.congr_deriv;change -1/(-t)=1/t;rw [neg_div_neg_eq]
  · filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    exact one_div_ne_zero ht.ne

theorem incoming_geometry {M:Model} {p:ℝ} (hp:p≠0) (u z:ℝ→Vec)
    (h:∀t,CanonicalAt M (energy p) u z t) (s:ℝ) (hn:∀t,phaseMean M (u t) (z t)≤0)
    (hb:∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0)):
    Tendsto (fun t=>chartVolume (u t)/(-t)) atBot (𝓝 (contractionSpeed M p (z s))) ∧
    (∀i,Tendsto (fun t=>t*phaseH M (u t) (z t) i) atBot (𝓝 (kasnerIndex M p (z s) i))) ∧
    (∀i,Tendsto (fun t=>logScale (u t) i/log (-t)) atBot (𝓝 (kasnerIndex M p (z s) i))) ∧
    (∀φ:ℝ→ℝ,(∀t,HasDerivAt φ (p/chartVolume (u t)) t)→
      Tendsto (fun t=>φ t/log (-t)) atBot (𝓝 (scalarIndex M p (z s)))):=by
  let V:=fun t=>chartVolume (u t);let S:=contractionSpeed M p (z s)
  have hS:0<S:=speed_pos M hp _
  have hd t:HasDerivAt V (deriv V t) t:=(volume_along (h t).u0 (h t).u1 (h t).u2).differentiableAt.hasDerivAt
  have hD:=incoming_volume_velocity hp u z h s hn hb
  have hV:Tendsto (fun t=>V t/(-t)) atBot (𝓝 S):=by
    apply VolumeClock.diverging_past (G:=fun _=>(-1:ℝ)) hd
      (Eventually.of_forall (fun t=>(hasDerivAt_id t).neg)) (Eventually.of_forall (fun _=>by norm_num))
      tendsto_neg_atBot_atTop
    simpa only [V,S,contractionSpeed,div_neg,div_one,neg_neg] using hD.neg
  have hDir i:Tendsto (fun t=>t*phaseH M (u t) (z t) i) atBot (𝓝 (kasnerIndex M p (z s) i)):=by
    have HH:=((incoming_directional_rates hp u z h s hn hb i).div hV hS.ne').neg
    rw [show -(irCharge M p (z s) i/M.γ/S)=kasnerIndex M p (z s) i by
      dsimp [S,kasnerIndex,contractionSpeed];field_simp [M.γ_pos.ne',(mean_positive M hp _).ne']] at HH
    apply HH.congr
    intro t;change -(V t*phaseH M (u t) (z t) i/(V t/(-t)))=_
    rw [div_div_eq_mul_div];field_simp [show V t≠0 from (exp_pos _).ne']
  refine ⟨hV,hDir,fun i=>log_past_clock (fun t=>scale_derivative (h t) i) (hDir i),?_⟩
  intro φ hφ
  apply log_past_clock hφ
  have HH:=((tendsto_const_nhds (x:=-p)).div hV hS.ne')
  apply HH.congr
  intro t;change -p/(V t/(-t))=t*(p/V t)
  rw [div_div_eq_mul_div];ring

theorem kasner_constraint (M:Model) {p:ℝ} (hp:p≠0) (Z:Vec):
    (kasnerIndex M p Z 0+kasnerIndex M p Z 1+kasnerIndex M p Z 2=1) ∧
    (kasnerIndex M p Z 0)^2+(kasnerIndex M p Z 1)^2+(kasnerIndex M p Z 2)^2+
      8*π*M.G*(scalarIndex M p Z)^2=1:=by
  let m:=incomingMean M p Z
  have hm:m≠0:=(mean_positive M hp Z).ne'
  have H:m^2=4*π*M.G*M.γ^2*p^2/3+shape Z/6:=Real.sq_sqrt (by
    positivity [pi_pos,M.G_pos,M.γ_pos,sq_pos_of_ne_zero hp,shape_nonneg Z])
  change (-(Z 0-center Z-m)/(3*m)+ -(Z 1-center Z-m)/(3*m)+ -(Z 2-center Z-m)/(3*m)=1) ∧ _
  constructor
  · unfold HamiltonFlow.center;field_simp [hm];ring
  · change (-(Z 0-center Z-m)/(3*m))^2+(-(Z 1-center Z-m)/(3*m))^2+(-(Z 2-center Z-m)/(3*m))^2+
        8*π*M.G*(-p/(3*m/M.γ))^2=1
    field_simp [hm,M.γ_pos.ne']
    unfold shape HamiltonFlow.center at H
    unfold HamiltonFlow.center
    linear_combination -6*H

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.incoming_geometry
#print axioms LQG.Phenomenology.CanonicalLife.kasner_constraint
