import LQG.Continuum.HanExactGaugeLaw
import LQG.Kinematics.TreeHaar
/-! Exact tree-gauge disintegration in the ACTUAL Han ensemble. Under
the positive absolute law pick b=true: the boost fibre is ∫|I|, NOT
|∫I|. Before any limit all tree links have independent Haar and are
independent of the measured gauge-fixed chord data. For b=false this is
an unnormalized signed Ward identity, not a probabilistic assertion. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal
namespace LQG.Continuum.HanBulk
open LQG.Kinematics.Graph CubeStar HanPolar PolarHaar
variable {V:Type*}[Fintype V][AddCommGroup V]
def latticeGraph (δ:Axis→V):LQG.Kinematics.Graph V (V×Axis):=⟨Prod.fst,fun e=>e.1+δ e.2⟩
theorem actual_gauge (δ:Axis→V)(w:V→SU2)(U:Links V):(latticeGraph δ).gauge w U=gaugeU δ w U:=rfl
def fiberNorm (δ:Axis→V)(A:ℕ)(l g:ℝ)(U:Links V):ℝ:=∫Y,‖model δ A l g (Y,U)‖ ∂siteBoosts V
theorem fiber_norm_cont (δ:Axis→V){A:ℕ}(ha:3 ≤ A){l:ℝ}(hl:0<l)(g:ℝ):Continuous (fiberNorm δ A l g):=by
  apply continuous_of_dominated (bound:=fun Y:BField V=>(fixedCap Y).toReal)
  · intro U;exact (fixed_link_integrable δ ha hl g U).norm.aestronglyMeasurable
  · intro U;apply Eventually.of_forall;intro Y
    have e:=ENNReal.toReal_mono (fixedCap_finite Y) (unconditioned_boost_bound δ ha hl g (Y,U))
    simpa only [norm_norm,←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] using e
  · exact integrable_toReal_of_lintegral_ne_top fixedCap_meas.aemeasurable fixedCap_cost.ne
  · exact Eventually.of_forall fun Y=>(fixed_link_continuous δ A l g Y).norm
theorem fiber_norm_gauge (δ:Axis→V)(w:V→SU2)(A:ℕ)(l g:ℝ)(U:Links V):fiberNorm δ A l g (gaugeU δ w U)=fiberNorm δ A l g U:=by
  let f(Y:BField V):=‖model δ A l g (Y,gaugeU δ w U)‖
  have M:Measurable f:=((model_meas δ A l g).comp (measurable_id.prodMk measurable_const)).norm
  have P:=turn_law w
  have J:=integral_map P.measurable.aemeasurable (M.aestronglyMeasurable (μ:=Measure.map (turned w) (siteBoosts V)))
  rw [P.map_eq] at J
  apply J.trans;apply integral_congr_ae;exact Eventually.of_forall (fun Y=>congrArg norm (integrand_gauge δ w A l g Y U))
def linkWeight (b:Bool)(δ:Axis→V)(A:ℕ)(l g:ℝ)(U:Links V):ℝ:=if b then fiberNorm δ A l g U else (effectiveWeight δ A l g U).re
theorem link_weight_cont (b:Bool)(δ:Axis→V){A:ℕ}(ha:3 ≤ A){l:ℝ}(hl:0<l)(g:ℝ):Continuous (linkWeight b δ A l g):=by
  cases b
  · exact Complex.continuous_re.comp (effective_continuous δ ha hl g)
  · exact fiber_norm_cont δ ha hl g
theorem link_weight_gauge (b:Bool)(δ:Axis→V)(w:V→SU2)(A:ℕ)(l g:ℝ)(U:Links V):
 linkWeight b δ A l g ((latticeGraph δ).gauge w U)=linkWeight b δ A l g U:=by
  cases b
  · exact congrArg Complex.re (effective_gauge δ w A l g U)
  · exact fiber_norm_gauge δ w A l g U
variable (δ:Axis→V){r:V}(T:RootedTree (latticeGraph δ) r)[DecidablePred T.chosen]
theorem inflate_cont:Continuous T.inflate:=by
  apply continuous_pi;intro e;by_cases h:T.chosen e
  · simp only [RootedTree.inflate,h,dite_true];exact continuous_const
  · simp only [RootedTree.inflate,h,dite_false];exact continuous_apply _
theorem physical_tree_split (b:Bool){A:ℕ}(ha:3 ≤ A){l:ℝ}(hl:0<l)(g:ℝ)
 (f:C(T.TreeLinks→SU2,ℝ))(q:C(T.Chords→SU2,ℝ)):
 (∫U:Links V, f (fun i:T.TreeLinks=>U i) * (q (T.chords U)*linkWeight b δ A l g U) ∂linkRotations V)=
 (∫u,f u ∂graphHaar T.TreeLinks)*(∫z,q z*linkWeight b δ A l g (T.inflate z) ∂graphHaar T.Chords):=by
  let k(z:T.Chords→SU2):=q z*linkWeight b δ A l g (T.inflate z)
  have c:Continuous k:=q.continuous.mul ((link_weight_cont b δ ha hl g).comp (inflate_cont δ T))
  let F(p:(T.TreeLinks→SU2)×(T.Chords→SU2)):=f p.1*k p.2
  have mc:Continuous F:=(f.continuous.comp continuous_fst).mul (c.comp continuous_snd)
  have J:=integral_map (μ:=graphHaar (V×Axis)) T.joint_Haar.measurable.aemeasurable mc.aestronglyMeasurable
  rw [T.joint_Haar.map_eq] at J
  have arg(U:Links V):linkWeight b δ A l g (T.inflate (T.chords U))=linkWeight b δ A l g U:=by
    rw [T.inflate_chords];exact link_weight_gauge b δ (T.frame U) A l g U
  calc _=∫U:Links V,F ((fun i:T.TreeLinks=>U i),T.chords U) ∂linkRotations V:=by
         apply integral_congr_ae;exact Eventually.of_forall (fun U=>by simp only [F,k,arg])
       _=∫p,F p ∂(graphHaar T.TreeLinks).prod (graphHaar T.Chords):=J.symm
       _=_:=integral_prod_mul _ _
#print axioms fiber_norm_gauge
#print axioms physical_tree_split
end LQG.Continuum.HanBulk
