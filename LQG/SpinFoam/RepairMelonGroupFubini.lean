import LQG.SpinFoam.RepairMelonGroupFlags
namespace LQG.SpinFoam.Melon
open Complex Matrix Finset MeasureTheory LightlikePort Edge Magnetic
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section
set_option maxHeartbeats 250000

abbrev PropSample := (Rays × Groups) × ℂ

lemma varying_prop_meas (γ:ℝ)(n:Spins)(b:External→ℕ)(A:Boundary)(e:Face) :
    Measurable (fun t:Rays×Groups=>propagator γ (boundary n b A t.1) t.2 e) := by
  let E:PropSample→Rays×Point := fun t=>(t.1.1,(t.1.2,fun _=>t.2))
  have eM:Measurable E := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk
      (Measurable.of_eval (fun _=>measurable_snd)))
  have pM:Measurable (fun t:PropSample=>phase γ A (E t).1 (E t).2 e):=
    (phase_meas γ A e).comp eM
  have G(i:Tet)(p q:Fin 2):Measurable (fun t : PropSample=>
      (fixLast t.1.2 i).val p q):=(fix_entry i p q).comp (measurable_snd.comp measurable_fst)
  have Z:Measurable (fun t : PropSample=>t.2):=measurable_snd
  have endM(i:Tet):Measurable (fun t:PropSample=>transport (fixLast t.1.2 i) (chart t.2)):=by
    have el(p q:Fin 2):Measurable (fun t:PropSample=>conj ((fixLast t.1.2 i).val p q)):=
      Complex.continuous_conj.measurable.comp (G i p q)
    exact (((el 0 0).mul measurable_const).add ((el 1 0).mul measurable_snd)).prodMk
      (((el 0 1).mul measurable_const).add ((el 1 1).mul measurable_snd))
  have sizeM(i:Tet):Measurable (fun t:PropSample=>sizeSq (transport (fixLast t.1.2 i) (chart t.2))):=by
    unfold sizeSq
    exact (Complex.continuous_normSq.measurable.comp (measurable_fst.comp (endM i))).add
      (Complex.continuous_normSq.measurable.comp (measurable_snd.comp (endM i)))
  have mM:Measurable (fun t:PropSample=>pairMass (fixLast t.1.2 e.val.1)
      (fixLast t.1.2 e.val.2) t.2):=by
    simp only [pairMass,←frame_length_form]
    exact (sizeM e.val.1 |>.mul (sizeM e.val.2)).inv
  have eq(t:PropSample):weightedFace γ (boundary n b A t.1.1) t.1.2 e t.2 =
      (coherentPhase γ*(dim (degreeAt n b e):ℂ))*
      ((pairMass (fixLast t.1.2 e.val.1) (fixLast t.1.2 e.val.2) t.2:ℂ)*
      phase γ A (E t).1 (E t).2 e^degreeAt n b e) := by
    unfold weightedFace chartDensity pairMass
    rw [wedge_power,←frame_length_form,←frame_length_form]
    simp only [boundary,dim,phase,E,ofReal_add,ofReal_natCast,ofReal_one,ofReal_inv,div_eq_mul_inv]
    ring
  have hm:Measurable (fun t:PropSample=>weightedFace γ (boundary n b A t.1.1) t.1.2 e t.2):=by
    simp_rw [eq]
    exact measurable_const.mul ((Complex.measurable_ofReal.comp mM).mul (pM.pow_const _))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma propPair_meas (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(e:Face) :
    Measurable (fun t:Rays×GroupPair=>propPair γ n b A B t.1 t.2 e) := by
  unfold propPair
  have m₁ : Measurable (fun t:Rays×GroupPair=>(t.1,t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m₂ : Measurable (fun t:Rays×GroupPair=>(t.1,t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h₁ := (varying_prop_meas γ n b A e).comp m₁
  have h₂ := (varying_prop_meas γ n b B e).comp m₂
  exact (Complex.continuous_conj.measurable.comp h₁).mul h₂

lemma groupPairKernel_meas (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary) :
    Measurable (groupPairKernel γ n b A B) :=
  Finset.measurable_prod _ (fun e _=>propPair_meas γ n b A B e)

lemma radial_integrable : Integrable radialVertex gaugeHaar := by
  have Z (G:Groups): ‖∏e,propagator 0 nullData G e‖=radialVertex G:=by
    rw [zero_product_phase 0 nullData (fun _=>rfl),norm_mul,norm_pow,unitFacePhase_norm,
      one_pow,one_mul,norm_real,Real.norm_of_nonneg (radialVertex_pos G).le]
  simpa only [Z] using (vertex_absolutely_convergent 0 nullData).norm

lemma vertex_prod_bound (γ:ℝ)(n:Spins)(b:External→ℕ)(A:Boundary)(u:Rays)(g:Groups) :
    ‖∏e:Face,propagator γ (boundary n b A u) g e‖ ≤ spinDims n b * radialVertex g := by
  unfold spinDims radialVertex
  rw [norm_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (f:=fun e:Face=>‖propagator γ (boundary n b A u) g e‖)
    (fun e _=>norm_nonneg _)
  intro e he
  simpa only [boundary,dim,fixLast_eq_gauge] using
    face_norm_general_bound γ (boundary n b A u) g e

lemma groupPairKernel_L1 (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary) :
    Integrable (groupPairKernel γ n b A B) (U.prod groupPairMeasure) := by
  let h:GroupPair→ℝ:=fun g=>radialVertex g.1*radialVertex g.2
  have hi:Integrable h groupPairMeasure:=radial_integrable.mul_prod radial_integrable
  have hi':Integrable (fun t:Rays×GroupPair=>spinDims n b^2*h t.2)
      (U.prod groupPairMeasure) := (hi.comp_snd U).const_mul _
  apply hi'.mono' (groupPairKernel_meas γ n b A B).aestronglyMeasurable
  apply ae_of_all
  intro t
  unfold groupPairKernel propPair h
  simp only [prod_mul_distrib,←map_prod,norm_mul,norm_conj]
  calc
    _ ≤ (spinDims n b*radialVertex t.2.1)*(spinDims n b*radialVertex t.2.2) :=
      mul_le_mul (vertex_prod_bound γ n b A t.1 t.2.1) (vertex_prod_bound γ n b B t.1 t.2.2)
        (norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _=>(dim_pos _).le)
          (radialVertex_pos _).le)
    _ = _ := by ring

theorem groupPair_exact (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ) :
    pairTerm γ b A B ca cb n =
      (conj ((-1:ℂ)^ca)*(-1:ℂ)^cb)*
      ((faceWeight n * sewWeight n b:ℝ):ℂ) *
      (∫g:GroupPair,∫u:Rays, groupPairKernel γ n b A B (u,g) ∂U ∂groupPairMeasure) := by
  have per (u:Rays) : conj (finiteVertex γ (boundary n b A u) ca)* finiteVertex γ (boundary n b B u) cb =
      (conj ((-1:ℂ)^ca)*(-1:ℂ)^cb)*
      (∫g:GroupPair,groupPairKernel γ n b A B (u,g) ∂groupPairMeasure) := by
    unfold finiteVertex vertexAmplitude groupPairKernel propPair
    simp only [prod_mul_distrib,←map_prod,map_mul,←integral_conj]
    rw [show (∫g:GroupPair,(conj (∏e:Face,propagator γ (boundary n b A u) g.1 e)) *
      ∏e:Face,propagator γ (boundary n b B u) g.2 e ∂groupPairMeasure) =
      (∫G:Groups,conj (∏e:Face,propagator γ (boundary n b A u) G e) ∂gaugeHaar) *
      (∫G:Groups,∏e:Face,propagator γ (boundary n b B u) G e ∂gaugeHaar) from
        integral_prod_mul (fun G:Groups=>conj (∏e:Face,propagator γ (boundary n b A u) G e))
          (fun G:Groups=>∏e:Face,propagator γ (boundary n b B u) G e)]
    ring
  unfold pairTerm
  simp_rw [per]
  rw [integral_const_mul, integral_integral_swap (f:=fun u:Rays=>fun g:GroupPair=>groupPairKernel γ n b A B (u,g))
    (groupPairKernel_L1 γ n b A B)]
  ring



#print axioms groupPair_exact
end
end LQG.SpinFoam.Melon
