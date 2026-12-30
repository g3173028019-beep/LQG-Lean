import LQG.SpinFoam.MelonVertexDensity
/-! In the dual orientation one holonomy wedge is complex-conjugated.
This is the closed two-wedge multiplier, in the presence of the *same*
coherent resolution flags on the two vertices. Joint positive mass is
finite on all eight full Lorentz Haar factors, twenty CP¹ charts and
sixteen normalized coherent-frame variables. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset LightlikePort
open scoped ComplexConjugate
noncomputable section
abbrev Sample:=Rays×(Point×Point)
abbrev μ:Measure Sample:=U.prod (baseMeasure.prod baseMeasure)
attribute [local irreducible] mass phase
def pairMass₀(x:Sample):ℝ:=mass x.2.1*mass x.2.2
lemma pairMass_pos(x:Sample):0 < pairMass₀ x:=by unfold pairMass₀;exact mul_pos (mass_positive x.2.1) (mass_positive x.2.2)
lemma pairMass_L1:Integrable pairMass₀ μ:=by
  have h:Integrable (fun _:Rays=>(1:ℝ)) U:=integrable_const _
  change Integrable (fun x:Sample=>mass x.2.1*mass x.2.2) (U.prod (baseMeasure.prod baseMeasure))
  simpa only [one_mul] using h.mul_prod (mass_L1.mul_prod mass_L1)
def cycle(γ:ℝ)(A B:Boundary)(x:Sample)(e:Face):ℂ:=conj (phase γ A x.1 x.2.1 e)*phase γ B x.1 x.2.2 e
lemma cycle_le(γ:ℝ)(A B:Boundary)(x:Sample)(e:Face):‖cycle γ A B x e‖≤1:=by
  rw [cycle,norm_mul,norm_conj];exact mul_le_one₀ (phase_bound γ A x.1 x.2.1 e) (norm_nonneg _) (phase_bound γ B x.1 x.2.2 e)
lemma cycle_meas(γ:ℝ)(A B:Boundary)(e:Face):Measurable (fun t=>cycle γ A B t e):=by
  unfold cycle;exact (continuous_conj.measurable.comp ((phase_meas γ A e).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
    ((phase_meas γ B e).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
attribute [local irreducible] cycle pairMass₀
def extFactor(γ:ℝ)(A B:Boundary)(b:External→ℕ)(t:Sample):ℂ:=↑(pairMass₀ t)*∏e:External,(cycle γ A B t e)^b e
lemma ext_bound(γ:ℝ)(A B:Boundary)(b:External→ℕ)(t:Sample):‖extFactor γ A B b t‖≤pairMass₀ t:=
  contracted_product (fun e:External=>cycle γ A B t e) b (pairMass₀ t) (pairMass_pos t).le (fun e=>cycle_le γ A B t e)
lemma ext_meas(γ:ℝ)(A B:Boundary)(b:External→ℕ ):Measurable (extFactor γ A B b):=by
  unfold extFactor pairMass₀;exact ((Complex.measurable_ofReal.comp (((mass_meas.comp (measurable_fst.comp measurable_snd)).mul (mass_meas.comp (measurable_snd.comp measurable_snd)))))).mul
   (Finset.measurable_prod univ (fun i _=>(cycle_meas γ A B i).pow_const _))
def barePair(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(t:Sample):ℂ:=
  conj (vec γ n b A t.1 t.2.1)*vec γ n b B t.1 t.2.2
lemma pair_factor(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(t:Sample):
    barePair γ n b A B t=extFactor γ A B b t*∏i:Internal,cycle γ A B t i ^n i:=by
  have eq:barePair γ n b A B t=↑(pairMass₀ t)*∏e:Face,(cycle γ A B t e)^degreeAt n b e:=by
    simp only [barePair,vec,cycle,pairMass₀,map_mul,map_prod,map_pow,conj_ofReal,ofReal_mul,mul_pow,prod_mul_distrib];ring
  rw [eq,←Fintype.prod_subtype_mul_prod_subtype inside];simp only [degree_in,degree_out,extFactor];ring
lemma pair_L1(γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary):Integrable (barePair γ n b A B) μ:=by
  have iden:=funext (pair_factor γ n b A B)
  rw [iden];let f:=fun t:Sample=>∏i:Internal,cycle γ A B t i^n i
  have fm:Measurable f:=Finset.measurable_prod _ (fun i _=>(cycle_meas γ A B i).pow_const _)
  have fb (t:Sample):‖f t‖≤1:=by
    have k:=contracted_product (fun i:Internal=>cycle γ A B t i) n 1 (by norm_num) (fun i=>cycle_le γ A B t i)
    simpa only [ofReal_one,one_mul] using k
  change Integrable (fun t:Sample=>extFactor γ A B b t*f t) μ
  apply pairMass_L1.mono' ((ext_meas γ A B b).mul fm).aestronglyMeasurable
  apply ae_of_all;intro t;change ‖extFactor γ A B b t*f t‖≤_;rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) (fb t)).trans (ext_bound γ A B b t)
#print axioms pair_factor
#print axioms pair_L1
end
end LQG.SpinFoam.Melon
