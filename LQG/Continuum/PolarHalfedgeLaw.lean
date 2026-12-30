import LQG.Continuum.LorentzPolarDisintegration
/-! Product Haar disintegration and seven positive-boost coordinates at one
four-dimensional site. Pauli-axis rotations are Haar-distributed, but only
their sphere orbit enters the Hermitian boost matrix. Its two compact angular
coordinates are not confused with an independent link rotation. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ENNReal
namespace LQG.Continuum.PolarHaar
open LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort CubeStar
abbrev AxisData:=ℝ×SU2
abbrev halfLaw:Measure AxisData:=radialHaar.prod H
abbrev DrawData:=AxisData×SU2
abbrev drawLaw:Measure DrawData:=halfLaw.prod H
instance radialSigma:SigmaFinite radialHaar:=by
  unfold radialHaar;apply SigmaFinite.withDensity_of_ne_top'
  intro r;exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
def pos (y:AxisData):Frame:=boost y.1 y.2
def full (y:DrawData):Frame:=pos y.1*embed y.2
theorem full_meas:Measurable full:=(boost_meas.comp measurable_fst).mul (compact_embed_cont.measurable.comp measurable_snd)
theorem full_law:MeasurePreserving full drawLaw haarC:=by
  refine ⟨full_meas,?_⟩;ext B hB
  let f:=B.indicator (fun _:Frame=>(1:ℝ≥0∞))
  have hf:Measurable f:=measurable_const.indicator hB
  rw [←lintegral_indicator_one hB,←lintegral_indicator_one (μ:=haarC) hB]
  change (∫⁻G,f G ∂Measure.map full drawLaw)=∫⁻G,f G ∂haarC
  rw [lintegral_map hf full_meas]
  have F:Measurable (fun y:DrawData=>f (full y)):=hf.comp full_meas
  have I: (∫⁻y:DrawData,f (full y) ∂drawLaw)=∫⁻r,∫⁻u:SU2,∫⁻w:SU2,f (boost r u*embed w) ∂H ∂H ∂radialHaar:=by
    rw [lintegral_prod (μ:=halfLaw) (ν:=H) _ F.aemeasurable]
    rw [lintegral_prod (μ:=radialHaar) (ν:=H) _ F.lintegral_prod_right'.aemeasurable]
    rfl
  exact I.trans (disintegrate hf).symm
abbrev BConfig:=Fin 7→AxisData
abbrev positiveLaw:Measure BConfig:=Measure.pi fun _:Fin 7=>halfLaw
def frames (y:BConfig):Config:=fun i=>pos (y i)
theorem frames_meas:Measurable frames:=Measurable.of_eval (fun i:Fin 7=>boost_meas.comp (measurable_pi_apply i))
theorem local_frame_radial (m:ℕ)(z:Fin 7→DrawData)(e:CubeStar.Edge):
 edgeValue (kth m) (pin (fun i=>full (z i))) e=edgeValue (kth m) (pin (frames (fun i=>(z i).1))) e:=by
  let U:Half→SU2:=Fin.cases 1 (fun i=>(z i).2)
  have E(h:Half):pin (fun i=>full (z i)) h=pin (frames (fun i=>(z i).1)) h*embed (U h):=by
    induction h using Fin.cases with
    | zero=>simp [pin,U]
    | succ i=>rfl
  have T:=recenter_radial (pin (frames (fun i=>(z i).1)) e.1) (pin (frames (fun i=>(z i).1)) e.2) (U e.1) (U e.2)
  unfold edgeValue kth kernel;rw [E,E,T]
theorem boost_star_law (m:ℕ):
 (∫⁻y:BConfig,star (kth m) (frames y) ∂positiveLaw)=(∫⁻G:Config,star (kth m) G ∂starHaar):=by
  have S:Measurable (star (kth m):Config→ℝ≥0∞):=by
    apply Finset.measurable_prod;intro e _;exact (kth_meas m).comp (G_meas e)
  let μ:=Measure.pi fun _:Fin 7=>drawLaw
  have P:MeasurePreserving (fun z:Fin 7→DrawData=>fun i=>(z i).1) μ positiveLaw:=
    measurePreserving_pi (fun _:Fin 7=>drawLaw) (fun _:Fin 7=>halfLaw) (fun _=>measurePreserving_fst)
  have Q:MeasurePreserving (fun z:Fin 7→DrawData=>fun i=>full (z i)) μ starHaar:=
    measurePreserving_pi _ _ (fun _=>full_law)
  have N:Measurable (fun x:BConfig=>star (kth m) (frames x)):=S.comp frames_meas
  apply (P.lintegral_comp N).symm.trans
  apply Eq.trans _ (Q.lintegral_comp S)
  apply lintegral_congr;intro z;apply Finset.prod_congr rfl;intro e _
  exact (local_frame_radial m z e).symm
#print axioms full_law
#print axioms boost_star_law
end LQG.Continuum.PolarHaar
