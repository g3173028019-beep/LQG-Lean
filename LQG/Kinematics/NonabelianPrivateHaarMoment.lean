import LQG.Kinematics.FluxInvariantMeasures
/-! Haar averaging a real nonabelian insertion, with both independently
read half-edge transports, annihilates any nontrivial spin on that edge.
The other edges and half-edge values may have arbitrary correlations. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Moment
open PL Surface Spin Spin.PW MeasureTheory Finset
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [Fintype E]
abbrev Raw (E:Type*):=(E→SU2)×SU2×SU2
def update (i:E) (z:SU2×Raw E):E→SU2:=Function.update z.2.1 i (z.2.2.1*z.1*z.2.2.2)
theorem update_cont (i:E):Continuous (update i):=by
  apply continuous_pi;intro j;by_cases e:j=i
  · subst j;simp only [update,Function.update_self];fun_prop
  · simp only [update,Function.update_of_ne e];fun_prop
def probe (i:E) (f:C(E→SU2,ℂ)):C(SU2,C(Raw E,ℂ)):=(f.comp ⟨_,update_cont i⟩).curry
theorem haar_zero (i:E) (s:E→Label) (positive:(s i).twiceJ≠0):(∫g,probe i (graphCoefficient E s) g ∂H)=0:=by
  ext z
  rw [ContinuousMap.integral_apply ((probe i _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let c:=∏e∈univ.erase i,coefficient (s e) (z.1 e)
  have atg(g:SU2):probe i (graphCoefficient E s) g z=coefficient (s i) (z.2.1*g*z.2.2)*c:=by
    change (∏e,coefficient (s e) (update i (g,z) e))=_
    have unchanged:(∏e∈univ.erase i,coefficient (s e) (update i (g,z) e))=c:=by
      apply prod_congr rfl;intro e he;rw [update,Function.update_of_ne (ne_of_mem_erase he)]
    rw [←mul_prod_erase univ _ (mem_univ i),unchanged,update,Function.update_self]
  simp only [atg,integral_mul_const]
  have mp:MeasurePreserving (fun g:SU2=>z.2.1*g*z.2.2) H H:=(measurePreserving_mul_right H z.2.2).comp (measurePreserving_mul_left H z.2.1)
  have eq:=integral_map mp.measurable.aemeasurable ((coefficientC (s i)).continuous.aestronglyMeasurable (μ:=H.map (fun g:SU2=>z.2.1*g*z.2.2)))
  rw [mp.map_eq] at eq
  change (∫g,coefficient (s i) g ∂H)=(∫g,coefficient (s i) (z.2.1*g*z.2.2) ∂H) at eq
  change _*c=0;rw [←eq,nontrivial_mean _ positive,zero_mul]
theorem annihilate (μ:Measure (Raw E)) [IsProbabilityMeasure μ] (i:E) (s:E→Label) (pos:(s i).twiceJ≠0) {v:ℂ}
    (constant:∀g:SU2,expectation μ (probe i (graphCoefficient E s) g)=v):v=0:=by
  have sm:=(expectation μ).integral_comp_comm (μ:=H) ((probe i (graphCoefficient E s)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [constant,integral_const] at sm
  rw [show H.real Set.univ=1 by simp,one_smul] at sm
  change v=expectation μ (∫g,probe i (graphCoefficient E s) g ∂H) at sm
  rwa [haar_zero i s pos,map_zero] at sm
#print axioms haar_zero
#print axioms annihilate
end LQG.Kinematics.Graph.AnalyticLines.Moment
