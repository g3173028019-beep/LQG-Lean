import LQG.SpinFoam.MelonIncidence
import LQG.SpinFoam.ZeroSpinSewing
import LQG.SpinFoam.OrbitalDensity
/-! One positive, spin-independent L¹ majorant on the *joint* four
noncompact Lorentz frames and ten complete projective charts. It is the
physical scalar propagator density, with one factor π per wedge because
we keep the original Barrett constants outside this measure. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset LightlikePort
noncomputable section
abbrev Groups:=Fin 4→Frame
abbrev Angles:=Face→ℂ
abbrev Point:=Groups×Angles
abbrev baseMeasure:Measure Point:=gaugeHaar.prod volume
def mass(x:Point):ℝ:=∏ e:Face,pairMass (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (x.2 e)
def nullData:Boundary:=⟨0,fun _=>(1,0),fun _=>(1,0),by intro _;norm_num [sizeSq],by intro _;norm_num [sizeSq]⟩
lemma fix_meas(i:Tet):Measurable (fun G:Groups=>fixLast G i):=by simp only [fixLast_eq_gauge];exact measurable_gauge_apply i
lemma fix_entry(i:Tet)(a b:Fin 2):Measurable (fun G:Groups=>(fixLast G i).val a b):=
  ((show Continuous (fun g:Frame=>g.val a b) from continuous_subtypeVal.matrix_elem a b).measurable.comp (fix_meas i))
lemma mass_positive(x:Point):0 < mass x:=by
  unfold mass;apply Finset.prod_pos;intro e _;exact Magnetic.pairMass_positive (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (x.2 e)
lemma mass_meas:Measurable mass:=by
  apply Finset.measurable_prod;intro e _
  simp only [pairMass,←frame_length_form]
  have G(i:Tet)(a b:Fin 2):Measurable (fun x:Point=>(fixLast x.1 i).val a b):=(fix_entry i a b).comp measurable_fst
  have Z:Measurable (fun x:Point=>x.2 e):=(measurable_pi_apply e).comp measurable_snd
  unfold sizeSq transport chart
  dsimp only [Prod.fst,Prod.snd];fun_prop (disch:=assumption)
lemma inner_mass(G:Groups):(∫z:Angles,mass (G,z))=Real.pi^(Fintype.card Face)*radialVertex G:=by
  change (∫z:Angles,∏e:Face,pairMass (fixLast G e.1.1) (fixLast G e.1.2) (z e))=_
  rw [integral_fintype_prod_volume_eq_prod (fun e:Face=>pairMass (fixLast G e.1.1) (fixLast G e.1.2))];simp_rw [frame_pair_radial_mass]
  simp only [prod_mul_distrib,prod_const,card_univ,radialVertex]
lemma inner_L1(G:Groups):Integrable (fun z:Angles=>mass (G,z)):=by
  change Integrable (fun z:Angles=>∏e:Face,pairMass (fixLast G e.1.1) (fixLast G e.1.2) (z e))
  exact Integrable.fintype_prod (μ:=fun _:Face=>(volume:Measure ℂ)) (f:=fun e:Face=>pairMass (fixLast G e.1.1) (fixLast G e.1.2)) (fun e=>frame_pair_integrable _ _)
lemma mass_L1:Integrable mass baseMeasure:=by
  haveI :SigmaFinite (volume:Measure Angles):=Measure.pi.sigmaFinite (fun _:Face=>(volume:Measure ℂ))
  apply (integrable_prod_iff mass_meas.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ inner_L1,?_⟩
  simp only [Real.norm_of_nonneg (mass_positive _).le,inner_mass]
  have H:Integrable radialVertex gaugeHaar:=by
    have Z:∀G:Groups,‖∏e,propagator 0 nullData G e‖=radialVertex G:=by
      intro G;rw [zero_product_phase 0 nullData (fun _=>rfl),norm_mul,norm_pow,unitFacePhase_norm,one_pow,one_mul,norm_real,Real.norm_of_nonneg (radialVertex_pos G).le]
    simpa only [Z] using (vertex_absolutely_convergent 0 nullData).norm
  exact H.const_mul _
#print axioms mass_L1
end
end LQG.SpinFoam.Melon
