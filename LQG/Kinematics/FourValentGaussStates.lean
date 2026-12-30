import LQG.Kinematics.ParallelCarrierBundle
import LQG.Kinematics.FourValentWilsonGram
/-! Embed the two coupling channels as genuine Gauss vectors on the
mixed AL configuration space; their generally non-orthogonal Gram matrix
has been calculated from the true four-link Haar law. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Coupled
open PL MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Idx:=Fin 2 ⊕ Fin 2
def sep (w:Fin 2→SU2):Pair:=(w 0,w 1)
def order (w:Idx→SU2):Four:=((w (.inl 0),w (.inl 1)),(w (.inr 0),w (.inr 1)))
theorem order_law:MeasurePreserving order (Infinite.edgeLaw Idx) ν:=by
  have m:Measurable order:=((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have s:MeasurePreserving sep (Infinite.edgeLaw (Fin 2)) μ:=⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),infinitePi_map_eval_prod (by decide:(0:Fin 2)≠1)⟩
  refine ⟨m,?_⟩;rw [←(Infinite.merge_law (Fin 2) (Fin 2)).map_eq,Measure.map_map m (Infinite.merge_law ..).measurable]
  exact (s.prod s).map_eq
def sample (B:Bundle.Net Idx): (Edge→SU2)→Four:=order ∘ Bundle.hol B
theorem sampled (B:Bundle.Net Idx):MeasurePreserving (sample B) Curved.law ν:=order_law.comp (Bundle.law B)
def chan (j:ℕ):Bool→C(Four,ℂ)
  | false=>⟨a j,a_cont j⟩
  | true=>⟨b j,b_cont j⟩
def pull (B:Bundle.Net Idx):Lp ℂ 2 ν→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (sampled B)
def wave (B:Bundle.Net Idx) (j:ℕ) (u:Bool):Hilbert:=pull B (ContinuousMap.toLp 2 ν ℂ (chan j u))
theorem rep (B:Bundle.Net Idx) (j:ℕ) (u:Bool):⇑(wave B j u)=ᵐ[Curved.law] fun v=>chan j u (sample B v):=
  (Lp.coeFn_compMeasurePreserving _ (sampled B)).trans ((sampled B).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ν (chan j u)))
theorem local_gauge (j:ℕ) (l r x y:SU2):K j (l*x*r⁻¹) (l*y*r⁻¹)=K j x y:=by
  unfold K;rw [show l*x*r⁻¹*(l*y*r⁻¹)⁻¹=l*(x*y⁻¹)*l⁻¹ from by group,Spin.character_conjugate]
theorem gauss (B:Bundle.Net Idx) (j:ℕ) (u:Bool):wave B j u∈SpinChart.fixed:=by
  intro g;apply Lp.ext
  have x:=Lp.coeFn_compMeasurePreserving (wave B j u) (gauge_law g)
  have y:=(gauge_law g).quasiMeasurePreserving.ae_eq_comp (rep B j u)
  filter_upwards [x,y,rep B j u] with v hx hy hz
  change gaugeOp g (wave B j u) v=wave B j u (graph.gauge g v) at hx
  change wave B j u (graph.gauge g v)=chan j u (sample B (graph.gauge g v)) at hy
  change wave B j u v=chan j u (sample B v) at hz
  rw [hx,hy,hz];cases u <;> simp only [chan,ContinuousMap.coe_mk,a,b,sample,Function.comp_apply,order,Bundle.gauge,local_gauge]
def ket (B:Bundle.Net Idx) (j:ℕ) (u:Bool):SpinChart.fixed:=⟨wave B j u,gauss B j u⟩
theorem channel_gram (B:Bundle.Net Idx) (j:ℕ) (u v:Bool):inner ℂ (ket B j u) (ket B j v)=(if u=v then 1 else 1/(j+1:ℂ)^2):=by
  change inner ℂ (pull B _) (pull B _)=_;rw [(pull B).inner_map_map,ContinuousMap.inner_toLp]
  have real (q:Bool) (z:Four):star (chan j q z)=chan j q z:=by cases q <;> simp only [chan,ContinuousMap.coe_mk,a,b,star_mul',realK]
  change (∫z,chan j v z*star (chan j u z) ∂ν)=_;simp only [real]
  cases u <;> cases v
  · exact (diagonal j).1
  · change (∫z,b j z*a j z ∂ν)=1/(j+1:ℂ)^2
    simp only [mul_comm (b j _) (a j _)];exact offdiag j
  · exact offdiag j
  · exact (diagonal j).2
#print axioms sampled
#print axioms gauss
#print axioms channel_gram
end LQG.Kinematics.Graph.Curved.Atlas.Coupled

