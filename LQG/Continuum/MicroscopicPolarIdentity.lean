import LQG.Continuum.PolarPairLinkLaw
import LQG.Continuum.OrientedFullFrameLaw
/-! Exact microscopic finite-lattice version of Han 2612.40411v1 Eqs.(1),(3):
the oriented, pinned half-frame integral with seven full SL(2,C) variables
per site and the polar integral with seven H³ boosts per site and one Haar
rotation per independent oriented link induce the same observable law. No
saddle expansion, large cutoff, gauge-fixing Jacobian guess or absolute-value
comparison in this identity. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar PolarHaar LQG.Kinematics.Graph LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
abbrev DrawField (V:Type*):=V→Fin 7→DrawData
abbrev draws (V:Type*)[Fintype V]:Measure (DrawField V):=Measure.pi (fun _:V=>Measure.pi fun _:Fin 7=>drawLaw)
def toFrames (Z:DrawField V):CubeStar.Field V:=fun v i=>full (Z v i)
def unpack (Z:DrawField V):BField V×RField V:=(fun v i=>(Z v i).1,fun v i=>(Z v i).2)
theorem frames_law:MeasurePreserving (toFrames (V:=V)) (draws V) (siteMeasure V):=
 measurePreserving_pi _ _ (fun _=>measurePreserving_pi (fun _:Fin 7=>drawLaw) (fun _:Fin 7=>haarC) (fun _=>full_law))
theorem split_law:MeasurePreserving (unpack (V:=V)) (draws V) ((siteBoosts V).prod (rotations V)):=by
  letI : IsProbabilityMeasure (graphHaar (Fin 7)):=by unfold graphHaar;infer_instance
  have q:=measurePreserving_arrowProdEquivProdArrow BConfig RSite V (fun _=>positiveLaw) (fun _=>graphHaar (Fin 7))
  exact q.comp (measurePreserving_pi (fun _:V=>Measure.pi fun _:Fin 7=>drawLaw) (fun _:V=>positiveLaw.prod (graphHaar (Fin 7)))
    (fun _=>measurePreserving_arrowProdEquivProdArrow AxisData SU2 (Fin 7) (fun _=>halfLaw) (fun _=>H)))
theorem full_retag (Z:DrawField V):
 pinned (toFrames Z)=retag (fieldOf (unpack Z).1) (pad (unpack Z).2):=by
  funext v h;induction h using Fin.cases with
  | zero=>simp [pinned,pin,retag,fieldOf,pad]
  | succ i=>rfl
theorem point_compare (δ:Axis→V)(A:ℕ)(l g:ℝ)(Z:DrawField V):
 fullModel δ A l g (toFrames Z)=model δ A l g ((unpack Z).1,effective δ (unpack Z).2):=by
  rw [fullModel,full_retag,model_retag,original_global];rfl
theorem microscopic_polar (δ:Axis→V)(A:ℕ)(l g:ℝ){f:ℂ→ℝ≥0∞}(hf:Measurable f):
 (∫⁻X,f (fullModel δ A l g X) ∂siteMeasure V)=∫⁻p,f (model δ A l g p) ∂originalMeasure V:=by
  let J(p:BField V×RField V):=f (model δ A l g (p.1,effective δ p.2))
  have h:=hf.comp (model_meas δ A l g)
  have hj:Measurable J:=h.comp (measurable_fst.prodMk ((effective_meas δ).comp measurable_snd))
  calc _=∫⁻Z,f (fullModel δ A l g (toFrames Z)) ∂draws V:=(frames_law.lintegral_comp (hf.comp (full_measurable δ A l g))).symm
       _=∫⁻Z,J (unpack Z) ∂draws V:=by apply lintegral_congr;intro Z;rw [point_compare]
       _=∫⁻p,J p ∂(siteBoosts V).prod (rotations V):=split_law.lintegral_comp hj
       _=∫⁻Y,∫⁻W,J (Y,W) ∂rotations V ∂siteBoosts V:=lintegral_prod J hj.aemeasurable
       _=∫⁻Y,∫⁻L,f (model δ A l g (Y,L)) ∂linkRotations V ∂siteBoosts V:=by
         apply lintegral_congr;intro Y;exact effective_law δ (hf.comp (model_slice δ A l g Y))
       _= _ :=(lintegral_prod (μ:=siteBoosts V) (ν:=linkRotations V) _ h.aemeasurable).symm
#print axioms split_law
#print axioms point_compare
#print axioms microscopic_polar
end LQG.Continuum.HanPolar
