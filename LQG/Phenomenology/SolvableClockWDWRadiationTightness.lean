import LQG.Phenomenology.SolvableClockWDWDenseDetectors
import LQG.Phenomenology.SolvableClockWDWSiteProjection

/-! # Every physical sLQC state concentrates in a bounded-width radiation front
For each norm tolerance a sufficiently broad *fixed* log-volume interval
around |s| captures the state at all sufficiently early or late clocks.
Neither smooth momentum nor any moment of the true volume is assumed. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.QuantumDensity Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def endTime (past:Bool)(τ:ℝ):ℝ:=if past then -τ else τ
def outputDensity(past:Bool)(f:ℝ→ℂ)(x:ℝ):ℝ:=
  if past then ‖waveEnvelope (forwardData f) x‖^2 else ‖waveEnvelope (backwardData f) (-x)‖^2

theorem density_mass {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):
    (∫x:ℝ,outputDensity past f x)=‖P.physical.toLp f‖^2:=by
  cases past
  · have H:=integral_neg_eq_self (fun x=>‖waveEnvelope (backwardData f) x‖^2) volume
    exact H.trans (whole_flux P false)
  · exact whole_flux P true

theorem core_window {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool){l r:ℝ}(h:l≤r):
    Tendsto (fun τ:ℝ=>sharpDetector f (endTime past τ) τ l r) atTop (𝓝 (∫x in l..r,outputDensity past f x)):=by
  cases past;exact (sharp_window_limit P h).1;exact (sharp_window_limit P h).2

theorem core_tight {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool){ε:ℝ}(hε:0<ε):
    ∃R:ℝ,0<R ∧ ∀ᶠ τ:ℝ in atTop,
    ‖keepSites ((binNodes τ (-R) R:Set ℕ)ᶜ) (siteTape (endTime past τ) (P.physical.toLp f))‖<ε:=by
  let M:=‖P.physical.toLp f‖^2
  by_cases hM:M=0
  · refine ⟨1,one_pos,Eventually.of_forall fun τ=>?_⟩
    have h:(P.physical.toLp f)=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hM)
    exact (keep_norm _ _).trans_lt (by rw [tape_norm,h,norm_zero];exact hε)
  have I:Integrable (outputDensity past f):=Integrable.of_integral_ne_zero (by rw [density_mass P past];exact hM)
  have H:=MeasureTheory.intervalIntegral_tendsto_integral I tendsto_neg_atTop_atBot (show Tendsto (fun r:ℝ=>r) atTop atTop from tendsto_id)
  rw [density_mass P past] at H
  have a:M-ε^2<M:=by nlinarith only [sq_pos_of_pos hε]
  obtain ⟨R,hR,hb⟩:=((eventually_gt_atTop (0:ℝ)).and (H.eventually (lt_mem_nhds a))).exists
  refine ⟨R,hR,?_⟩
  have T:=core_window P past (show -R≤R by linarith)
  filter_upwards [T.eventually (lt_mem_nhds hb)] with τ ht
  have V:=east_weight P (endTime past τ) τ (-R) R
  change M-ε^2<sharpDetector f (endTime past τ) τ (-R) R at ht
  change _=M-_ at V
  nlinarith only [ht,V,hε,norm_nonneg (keepSites ((binNodes τ (-R) R:Set ℕ)ᶜ) (siteTape (endTime past τ) (P.physical.toLp f)))]

theorem all_states_tight (g:Spe)(past:Bool){ε:ℝ}(hε:0<ε):
    ∃R:ℝ,0<R ∧ ∀ᶠ τ:ℝ in atTop,‖keepSites ((binNodes τ (-R) R:Set ℕ)ᶜ) (siteTape (endTime past τ) g)‖<ε:=by
  have e:0<ε/2:=by positivity
  obtain ⟨n,hn⟩:=((resolved_dense g).eventually (gt_mem_nhds e)).exists
  let P:=cut_resolved g n
  obtain ⟨R,hR,H⟩:=core_tight P past e
  refine ⟨R,hR,?_⟩;filter_upwards [H] with τ hτ
  have U:=(abs_le.mp (keep_lipschitz ((binNodes τ (-R) R:Set ℕ)ᶜ) (endTime past τ) g (P.physical.toLp (cutPacket g n)))).2
  rw [norm_sub_rev] at U
  change ‖P.physical.toLp (cutPacket g n)-g‖<ε/2 at hn
  linarith only [U,hn,hτ]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.all_states_tight
