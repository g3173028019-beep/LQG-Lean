import LQG.Kinematics.CurvedWilsonLaw
import LQG.Kinematics.VertexMultiplicity
import LQG.Kinematics.SpinLoopCharacters
import LQG.Kinematics.PolygonalHilbert
/-! The analytic extension strictly enlarges the gauge-invariant
kinematical sector: a nonzero-spin Wilson state of a curve plus its chord
is unit norm, Gauss invariant, and orthogonal to the pullback of *all*
PL L² states, not only the span of a selected finite graph. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory PL Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Hilbert:=Lp ℂ 2 Curved.law
def oldLift:PL.GlobalH→ₗᵢ[ℂ] Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ straight_law
def letter (j:ℕ):C(SU2,ℂ):=⟨character j,(Dc j).matrix_trace⟩
def groupWave (j:ℕ):Lp ℂ 2 H:=ContinuousMap.toLp 2 H ℂ (letter j)
def wave (c:AnalyticCurve) (j:ℕ):Hilbert:=Lp.compMeasurePreserving _ (single_loop c) (groupWave j)
theorem wave_eq (c:AnalyticCurve) (j:ℕ):
    ⇑(wave c j)=ᵐ[Curved.law] fun a=>character j (loopHol a c):=
  (Lp.coeFn_compMeasurePreserving _ (single_loop c)).trans ((single_loop c).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter j)))
def gaugeOp (g:Point→SU2):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (gauge_law g)
theorem wave_gauss (c:AnalyticCurve) (j:ℕ) (g:Point→SU2):gaugeOp g (wave c j)=wave c j:=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (wave c j) (gauge_law g),(gauge_law g).quasiMeasurePreserving.ae_eq_comp (wave_eq c j),wave_eq c j] with a h k l
  exact h.trans (k.trans ((by rw [gauge_loop,character_conjugate]:character j (loopHol (graph.gauge g a) c)=character j (loopHol a c)).trans l.symm))
theorem wave_inner (c:AnalyticCurve) (j k:ℕ):inner ℂ (wave c j) (wave c k)=if k=j then 1 else 0:=by
  rw [wave,wave]
  change inner ℂ ((Lp.compMeasurePreservingₗᵢ ℂ _ (single_loop c)) (groupWave j)) ((Lp.compMeasurePreservingₗᵢ ℂ _ (single_loop c)) (groupWave k))=_
  rw [LinearIsometry.inner_map_map,L2.inner_def,←character_orthonormal k j]
  apply integral_congr_ae;filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter j),ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter k)] with g v w
  change inner ℂ (groupWave j g) (groupWave k g)=_
  change (groupWave j g)=_ at v;change (groupWave k g)=_ at w;rw [v,w];rfl
theorem orthogonal_old (c:AnalyticCurve) (j:ℕ) (hj:j≠0) (u:PL.GlobalH):inner ℂ (oldLift u) (wave c j)=0:=by
  let m:=joint_pl_loop c
  let f:(PL.Segment→SU2)×SU2→ℂ:=fun q=>star (u q.1)*character j q.2
  have fm:Measurable f:=((continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable).comp measurable_fst).mul (((Dc j).matrix_trace.measurable).comp measurable_snd)
  have map:=integral_map m.measurable.aemeasurable (fm.stronglyMeasurable.aestronglyMeasurable (μ:=Curved.law.map (fun a=>(straightPart a,loopHol a c))))
  rw [m.map_eq] at map
  rw [L2.inner_def]
  calc _=∫a,f (straightPart a,loopHol a c) ∂Curved.law:=by
         apply integral_congr_ae;filter_upwards [Lp.coeFn_compMeasurePreserving u straight_law,wave_eq c j] with a h v
         change inner ℂ (Lp.compMeasurePreserving _ _ u a) (wave c j a)=_
         rw [h,v];simp [f,RCLike.inner_apply,mul_comm]
       _=∫q,f q ∂PL.law.prod H:=map.symm
       _=0:=by
         rw [show (∫q,f q ∂PL.law.prod H)=(∫a,star (u a) ∂PL.law)*(∫g,character j g ∂H) from integral_prod_mul (μ:=PL.law) (ν:=H) (fun a=>star (u a)) (character j)]
         rw [single_leg_selection,if_neg hj,mul_zero]

theorem not_old (c:AnalyticCurve) (j:ℕ) (hj:j≠0):wave c j∉Set.range oldLift:=by
  rintro ⟨u,eq⟩
  have h:=orthogonal_old c j hj u
  rw [eq,wave_inner,if_pos rfl] at h;exact one_ne_zero h
#print axioms wave_gauss
#print axioms wave_inner
#print axioms orthogonal_old
#print axioms not_old
end LQG.Kinematics.Graph.Curved
