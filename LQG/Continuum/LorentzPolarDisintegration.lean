import LQG.Continuum.AllBoostRate
import LQG.SpinFoam.RadialHaarBochner
import LQG.SpinFoam.GaugeOrbitTransport
/-! The full SL₂(C) Haar disintegration, for arbitrary measurable positive
observables, into a positive rapidity, an isotropic compact boost axis and
an independent compact rotation. No measurable eigenframe selector and no
radiality hypothesis on the observable. -/
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace LQG.Continuum.PolarHaar
open LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
abbrev Pair:=SU2×SU2
abbrev pairLaw:Measure Pair:=H.prod H
def act (G:Frame)(p:Pair):Frame:=embed p.1*G*embed p.2
def avg (f:Frame→ℝ≥0∞)(G:Frame):ℝ≥0∞:=∫⁻p:Pair,f (act G p) ∂pairLaw
theorem act_meas:Measurable (fun (z:Frame×Pair)=>act z.1 z.2):=by
  exact ((compact_embed_cont.measurable.comp (measurable_fst.comp measurable_snd)).mul measurable_fst).mul
    (compact_embed_cont.measurable.comp (measurable_snd.comp measurable_snd))
theorem avg_meas {f:Frame→ℝ≥0∞}(hf:Measurable f):Measurable (avg f):=(hf.comp act_meas).lintegral_prod_right'
theorem fixed_act (G:Frame):Measurable (fun p:Pair=>act G p):=
 ((compact_embed_cont.measurable.comp measurable_fst).mul_const G).mul (compact_embed_cont.measurable.comp measurable_snd)
theorem cartan_meas:Measurable cartanFrame:=by
  apply Continuous.measurable;apply Continuous.subtype_mk;apply continuous_pi;intro i;apply continuous_pi;intro j
  fin_cases i <;> fin_cases j <;> dsimp [cartanFrame] <;> fun_prop
theorem avg_invariant {f:Frame→ℝ≥0∞}(hf:Measurable f)(G:Frame)(u v:SU2):
 avg f (embed u*G*embed v)=avg f G:=by
  let rep(p:Pair):Pair:=(p.1*u,v*p.2)
  have P:MeasurePreserving rep pairLaw pairLaw:=(measurePreserving_mul_right H u).prod (measurePreserving_mul_left H v)
  have M:Measurable (fun p:Pair=>f (act G p)):=hf.comp (fixed_act G)
  have E(p:Pair):act (embed u*G*embed v) p=act G (rep p):=by simp [act,rep,map_mul,mul_assoc]
  unfold avg;simp_rw [E];exact P.lintegral_comp M
theorem avg_total {f:Frame→ℝ≥0∞}(hf:Measurable f):
 (∫⁻G,avg f G ∂haarC)=∫⁻G,f G ∂haarC:=by
  unfold avg
  rw [lintegral_lintegral_swap (f:=fun G:Frame=>fun p:Pair=>f (act G p)) (μ:=haarC) (ν:=pairLaw) (hf.comp act_meas).aemeasurable]
  have E(p:Pair):(∫⁻G:Frame,f (act G p) ∂haarC)=∫⁻G,f G ∂haarC:=by
    change (∫⁻G:Frame,(fun y=>f (y*embed p.2)) (embed p.1*G) ∂haarC)=_
    exact (lintegral_mul_left_eq_self (μ:=haarC) (fun y:Frame=>f (y*embed p.2)) (embed p.1)).trans (lintegral_mul_right_eq_self (μ:=haarC) f (embed p.2))
  simp_rw [E];simp
theorem kak {f:Frame→ℝ≥0∞}(hf:Measurable f):
 (∫⁻G,f G ∂haarC)=∫⁻r,avg f (cartanFrame r) ∂radialHaar:=by
  rw [←avg_total hf]
  have E(G:Frame):avg f G=avg f (cartanFrame (groupRapidity G)):=by
    obtain ⟨u,v,k⟩:=exists_positive_cartan G
    exact ((congrArg (avg f) k).trans (avg_invariant hf _ _ _))
  apply (lintegral_congr E).trans
  exact radial_positive_integral (fun r=>avg f (cartanFrame r)) ((avg_meas hf).comp cartan_meas)
def boost (r:ℝ)(u:SU2):Frame:=embed u*cartanFrame r*embed u⁻¹
theorem boost_meas:Measurable (fun z:ℝ×SU2=>boost z.1 z.2):=
 ((compact_embed_cont.measurable.comp measurable_snd).mul (cartan_meas.comp measurable_fst)).mul
 (compact_embed_cont.measurable.comp measurable_snd.inv)
theorem disintegrate {f:Frame→ℝ≥0∞}(hf:Measurable f):
 (∫⁻G,f G ∂haarC)=∫⁻r,∫⁻u:SU2,∫⁻w:SU2,f (boost r u*embed w) ∂H ∂H ∂radialHaar:=by
  rw [kak hf];apply lintegral_congr;intro r
  unfold avg;rw [lintegral_prod (μ:=H) (ν:=H) (fun p:Pair=>f (act (cartanFrame r) p)) (hf.comp (fixed_act (cartanFrame r))).aemeasurable]
  apply lintegral_congr;intro u
  have D(v:SU2):act (cartanFrame r) (u,v)=boost r u*embed (u*v):=by simp [act,boost,map_mul,mul_assoc]
  simp_rw [D]
  exact lintegral_mul_left_eq_self (fun w=>f (boost r u*embed w)) u
#print axioms kak
#print axioms disintegrate
end LQG.Continuum.PolarHaar
