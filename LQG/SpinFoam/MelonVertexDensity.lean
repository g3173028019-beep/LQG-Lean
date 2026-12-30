import LQG.SpinFoam.MelonUncutMeasure
/-! Every spin appears as a real dimension times an integer power of
a genuine transported Lorentzian wedge. This is an equality for the
original fixed-last-node finiteVertex, not a coherent surrogate. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
instance groupsSigma:SigmaFinite gaugeHaar:=by change SigmaFinite (Measure.pi (fun _:Fin 4=>LightlikePort.SL2C.haar));infer_instance
instance angSigma:SigmaFinite (volume:Measure Angles):=Measure.pi.sigmaFinite (fun _:Face=>(volume:Measure ℂ))
instance baseSigma:SigmaFinite baseMeasure:=inferInstanceAs (SigmaFinite (gaugeHaar.prod volume))
def phase(γ:ℝ)(D:Boundary)(u:Rays)(x:Point)(e:Face):ℂ:=
  eprlIntegrand γ 1 (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (chart (x.2 e)) (front u e) (back D u e)
lemma wedge_power(γ:ℝ)(n:ℕ)(X Y:Frame)(z ξ η:Spinor):
    eprlIntegrand γ n X Y z ξ η=eprlIntegrand γ 1 X Y z ξ η ^n:=by
  simp only [eprlIntegrand,coherentKernel,Nat.cast_one,pow_one,mul_pow,←exp_natCast_mul]
  congr 2;push_cast;ring
lemma phase_bound(γ:ℝ)(D:Boundary)(u:Rays)(x:Point)(e:Face):‖phase γ D u x e‖≤1:=by
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp;rw [←normSq_eq_norm_sq]
  simp only [phase,eprlIntegrand_normSq,pow_one];apply wedgeRatio_le_one (transport_ne_zero _ (chart_ne _)) (transport_ne_zero _ (chart_ne _))
  · exact (boundary 0 0 D u).source_norm e
  · exact (boundary 0 0 D u).sink_norm e
lemma phase_meas(γ:ℝ)(D:Boundary)(e:Face):Measurable (fun t:Rays×Point=>phase γ D t.1 t.2 e):=by
  have G(i:Tet)(a b:Fin 2):Measurable (fun x:Rays×Point=>(fixLast x.2.1 i).val a b):=(fix_entry i a b).comp (measurable_fst.comp measurable_snd)
  have Z:Measurable (fun x:Rays×Point=>x.2.2 e):=(measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have S:Measurable (fun t:Rays×Point=>front t.1 e):=(front_cont e).measurable.comp measurable_fst
  have T:Measurable (fun t:Rays×Point=>back D t.1 e):=(back_cont D e).measurable.comp measurable_fst
  unfold phase eprlIntegrand coherentKernel angular transport chart sizeSq herm antipode
  dsimp only [Prod.fst,Prod.snd];fun_prop (disch:=assumption)
def vec(γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays)(x:Point):ℂ:=
  (mass x:ℂ)*∏e:Face,phase γ D u x e ^degreeAt n b e
lemma contracted_product {J:Type*}[Fintype J](f:J→ℂ)(n:J→ℕ)(r:ℝ)(hr:0≤r)(b:∀i,‖f i‖≤1):
    ‖(r:ℂ)*∏i:J,f i^n i‖≤r:=by
  rw [norm_mul,norm_real,Real.norm_of_nonneg hr,norm_prod];apply mul_le_of_le_one_right hr
  apply Finset.prod_le_one₀ (fun i _=>norm_nonneg _);intro i _;rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (b i)
attribute [local irreducible] phase mass in
lemma vec_bound (γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays)(x:Point):‖vec γ n b D u x‖≤ mass x:=
  contracted_product (phase γ D u x) (degreeAt n b) (mass x) (mass_positive x).le (phase_bound γ D u x)
lemma vec_L1 (γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays):Integrable (vec γ n b D u) baseMeasure:=by
  apply mass_L1.mono' _ (ae_of_all _ (vec_bound γ n b D u))
  exact ((Complex.measurable_ofReal.comp mass_meas).mul (Finset.measurable_prod univ (fun e _=>
    ((phase_meas γ D e).comp (measurable_const.prodMk measurable_id)).pow_const _))).aestronglyMeasurable
def spinDims(n:Spins)(b:External→ℕ):ℝ:=∏e:Face,dim (degreeAt n b e)
def signPhase(γ:ℝ)(c:ℕ):ℂ:=(-1)^c*coherentPhase γ^(Fintype.card Face)
lemma density_eq(γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays)(x:Point):
    (∏e:Face,weightedFace γ (boundary n b D u) x.1 e (x.2 e))=
      coherentPhase γ^(Fintype.card Face)*(spinDims n b:ℂ)*vec γ n b D u x:=by
  have each(e:Face):weightedFace γ (boundary n b D u) x.1 e (x.2 e)=
      coherentPhase γ*(dim (degreeAt n b e):ℂ)*(pairMass (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (x.2 e):ℂ)*phase γ D u x e ^degreeAt n b e:=by
    unfold weightedFace chartDensity pairMass;rw [wedge_power,←frame_length_form,←frame_length_form]
    simp only [boundary,dim,phase,ofReal_add,ofReal_natCast,ofReal_one,ofReal_inv,div_eq_mul_inv];ring
  simp only [each,prod_mul_distrib,prod_const,card_univ,←ofReal_prod,spinDims,vec,mass];ring
lemma public_vertex(γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays)(c:ℕ):
    finiteVertex γ (boundary n b D u) c=signPhase γ c*(spinDims n b:ℂ)*∫x,vec γ n b D u x ∂baseMeasure:=by
  haveI :SigmaFinite (volume:Measure Angles):=Measure.pi.sigmaFinite (fun _:Face=>(volume:Measure ℂ))
  have eq(G:Groups):(∏e:Face,propagator γ (boundary n b D u) G e)=coherentPhase γ^(Fintype.card Face)*(spinDims n b:ℂ)*(∫z:Angles,vec γ n b D u (G,z)):=by
    rw [←integrate_ten_spinors,←integral_const_mul];exact integral_congr_ae (ae_of_all _ (fun z=>density_eq γ n b D u (G,z)))
  simp only [finiteVertex,vertexAmplitude,eq,integral_const_mul,signPhase,baseMeasure,integral_prod _ (vec_L1 γ n b D u)];ring
#print axioms public_vertex
end
end LQG.SpinFoam.Melon
