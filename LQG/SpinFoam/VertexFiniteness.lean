import LQG.SpinFoam.VertexRadialBound

/-! Absolute convergence of the *actual* native Lorentzian coherent EPRL
four-simplex vertex for every finite boundary labeling and real γ. Ten AF
chart integrals and four noncompact frame integrations. This does not assert
the unregularized five-frame integral or an arbitrary-complex internal spin sum converges. -/
namespace LQG.SpinFoam
open MeasureTheory Set Complex LightlikePort Finset
open scoped ENNReal ComplexConjugate
noncomputable section

theorem fixLast_eq_gauge (G : Fin 4 → Frame) (a : Tet) : fixLast G a = gauge G a := by
  induction a using Fin.lastCases with
  | last => exact (gaugeFixed G).trans (gauge_last G).symm
  | cast i => simp [fixLast]

private theorem all_faces_product {R : Type*} [CommMonoid R] (f : Tet → Tet → R) :
    (∏ e : Face, f e.val.1 e.val.2) = linkProd f := by
  let e : Face ≃ Σ a : Tet, {b : Tet // a < b} :=
    ⟨fun q => ⟨q.val.1, ⟨q.val.2,q.property⟩⟩, fun q => ⟨(q.1,q.2.val),q.2.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  calc
    _ = ∏ q : Σ a : Tet, {b : Tet // a<b}, f q.1 q.2.val :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = linkProd f := by
      rw [Fintype.prod_sigma]
      unfold linkProd
      apply prod_congr rfl
      intro i hi
      exact (prod_subtype (Finset.Ioi i) (by simp) (f i)).symm

theorem propagator_measurable (γ : ℝ) (D : Boundary) (e : Face) :
    Measurable (fun G => propagator γ D G e) := by
  have frameEval (a : Tet) (i j : Fin 2) : Measurable
      (fun t : (Fin 4 → Frame) × ℂ => (fixLast t.1 a).val i j) := by
    simp_rw [fixLast_eq_gauge]
    have hc : Continuous (fun g : Frame => g.val i j) := (show Continuous (fun g : Frame => g.val) from continuous_subtypeVal).matrix_elem i j
    exact hc.measurable.comp ((measurable_gauge_apply a).comp measurable_fst)
  have hm : Measurable (fun t : (Fin 4 → Frame) × ℂ => weightedFace γ D t.1 e t.2) := by
    unfold weightedFace chartDensity eprlIntegrand coherentKernel angular transport sizeSq chart
      herm antipode
    dsimp only [Prod.fst,Prod.snd]
    fun_prop (disch := assumption)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem face_norm_general_bound (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (e : Face) :
    ‖propagator γ D G e‖ ≤ ((D.twoSpin e : ℝ)+1)*
      sphericalBound (coshDist ((gauge G e.val.1)⁻¹ * gauge G e.val.2)) := by
  unfold propagator weightedFace
  rw [integral_const_mul,norm_mul,norm_mul,coherentPhase_norm]
  have h := general_edge_envelope γ (D.twoSpin e) (fixLast G e.val.1) (fixLast G e.val.2)
    (D.source_norm e) (D.sink_norm e)
  have hp : 0 ≤ Real.pi⁻¹*‖((D.twoSpin e:ℕ):ℂ)+1‖ := by positivity
  apply (mul_le_mul_of_nonneg_left h hp).trans_eq
  simp_rw [fixLast_eq_gauge]
  rw [show ((D.twoSpin e:ℂ)+1) = ((((D.twoSpin e:ℝ)+1):ℝ):ℂ) by norm_cast,norm_real,
    Real.norm_of_nonneg (by positivity)]
  field_simp

theorem vertex_absolutely_convergent (γ : ℝ) (D : Boundary) : converges γ D := by
  let F := fun G : Fin 4 → Frame => ∏ f, propagator γ D G f
  let C := ∏ f, ENNReal.ofReal ((D.twoSpin f:ℝ)+1)
  let H := fun G : Fin 4 → Frame => linkProd (fun a b => sphericalENN ((gauge G a)⁻¹ * gauge G b))
  have hbound (G : Fin 4 → Frame) : ‖F G‖ₑ ≤ C * H G := by
    rw [← ofReal_norm]
    simp only [F,norm_prod,ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),C,H]
    rw [← all_faces_product,← prod_mul_distrib]
    apply Finset.prod_le_prod
    intro f hf
    have h := ENNReal.ofReal_le_ofReal (face_norm_general_bound γ D G f)
    rw [ENNReal.ofReal_mul (by positivity)] at h
    simpa only [←ofReal_norm,sphericalENN] using h
  have hmeas : Measurable H := by
    unfold H linkProd
    apply Finset.measurable_prod
    intro a ha
    apply Finset.measurable_prod
    intro b hb
    exact sphericalENN_measurable.comp ((measurable_gauge_apply _).inv.mul (measurable_gauge_apply _))
  have hF : Integrable F haar4 := by
    refine ⟨((Finset.measurable_prod univ (fun f _ => propagator_measurable γ D f)).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    apply (lintegral_mono hbound).trans_lt
    rw [lintegral_const_mul _ hmeas]
    exact ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)) ten_propagator_envelopes_finite
  change Integrable F gaugeHaar
  have : gaugeHaar.IsHaarMeasure := by unfold gaugeHaar; infer_instance
  rw [Measure.isMulLeftInvariant_eq_smul gaugeHaar haar4]
  exact hF.smul_measure_nnreal

/-- No user-supplied convergence certificate remains for the coherent vertex. -/
def finiteVertex (γ : ℝ) (D : Boundary) (crossings : ℕ) : ℂ :=
  vertexAmplitude γ D crossings (vertex_absolutely_convergent γ D)

#print axioms propagator_measurable
#print axioms vertex_absolutely_convergent
#print axioms finiteVertex
end
end LQG.SpinFoam
