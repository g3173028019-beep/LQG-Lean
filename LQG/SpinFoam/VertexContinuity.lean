import LQG.SpinFoam.ZeroSpinGauge
import LQG.SpinFoam.MatchedFace

/-! Spin-uniform pointwise Cauchy-Schwarz bound, jointly continuous *fully
integrated* Lorentzian EPRL vertex in γ and all twenty coherent boundary rays
at fixed spin labels. The dominator is the actual zero-spin vertex; the
group integration need not be compactified. -/
namespace LQG.SpinFoam
open Complex MeasureTheory Finset
open scoped InnerProductSpace BigOperators
noncomputable section

theorem face_spin_bound (γ : ℝ) (n : ℕ) (X Y : Frame) (xi eta : Spinor)
    (hx : sizeSq xi=1) (hy : sizeSq eta=1) :
    ‖∫ u, chartDensity γ n X Y xi eta u‖ ≤ Real.pi / ((n:ℝ)+1) := by
  let p := γ*((n:ℝ)/2)
  rw [coherent_face_as_inner _ _ _ _ _ _ hx hy]
  apply (norm_inner_le_norm ..).trans_eq
  simp only [LightlikePort.principalSeries_norm]
  have h (z : Spinor) (hz : sizeSq z=1) : ‖coherentVector n p z hz‖=
      Real.sqrt (Real.pi/((n:ℝ)+1)) := by
    rw [←coherentVector_normalization n p z hz,Real.sqrt_sq (norm_nonneg _)]
  change ‖coherentVector n p xi hx‖ * ‖coherentVector n p (antipode eta) _‖=_
  rw [h,h,Real.mul_self_sqrt (by positivity)]

theorem spin_dimension_cancels (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (e : Face) :
    ‖propagator γ D G e‖ ≤ 1 := by
  unfold propagator weightedFace
  rw [integral_const_mul,norm_mul,norm_mul,coherentPhase_norm]
  have h := face_spin_bound γ (D.twoSpin e) (fixLast G e.val.1) (fixLast G e.val.2)
    (D.source e) (D.sink e) (D.source_norm e) (D.sink_norm e)
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  have hd : (D.twoSpin e:ℝ)+1≠0 := by positivity
  rw [show ((D.twoSpin e:ℂ)+1) = (↑((D.twoSpin e:ℝ)+1):ℂ) by norm_cast,norm_real,
    Real.norm_of_nonneg (by positivity)]
  field_simp [Real.pi_ne_zero]

theorem coherentPhase_continuous : Continuous coherentPhase := by
  unfold coherentPhase
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact_mod_cast (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity : 0<1+x^2))).ne'

def zeroBoundary (D : Boundary) : Boundary := { D with twoSpin := fun _ => 0 }
def gammaEnvelope (D : Boundary) (G : Fin 4 → Frame) : ℝ :=
  (∏ e,((D.twoSpin e:ℝ)+1))*‖∏ e,propagator 0 (zeroBoundary D) G e‖

theorem gammaEnvelope_integrable (D : Boundary) : Integrable (gammaEnvelope D) gaugeHaar :=
  (vertex_absolutely_convergent 0 (zeroBoundary D)).norm.const_mul _

theorem uniform_envelope (γ : ℝ) (D D₀ : Boundary) (hn : ∀ e,D.twoSpin e=D₀.twoSpin e)
    (G : Fin 4 → Frame) : ‖∏ e,propagator γ D G e‖ ≤ gammaEnvelope D₀ G := by
  simp only [gammaEnvelope,norm_prod,←prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro e he
  rw [←groupFace_fixed 0 (zeroBoundary D₀) G e,zero_face_modulus 0 (zeroBoundary D₀) _ e rfl,←hn e]
  simpa only [fixLast_eq_gauge] using face_norm_general_bound γ D G e

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

theorem chart_integral_continuous {γ : P → ℝ} {xi eta : P → Spinor} (n : ℕ) (X Y : Frame)
    (hg : Continuous γ) (hx : Continuous xi) (hy : Continuous eta)
    (ux : ∀ s,sizeSq (xi s)=1) (uy : ∀ s,sizeSq (eta s)=1) :
    Continuous (fun s => ∫ u,chartDensity (γ s) n X Y (xi s) (eta s) u) := by
  have e (u : ℂ) : pairMass X Y u=((sizeSq (transport X (chart u)) *sizeSq (transport Y (chart u)))⁻¹) := by
    simp [pairMass,frame_length_form]
  apply continuous_of_dominated (bound := pairMass X Y)
  · exact fun s => (chartDensity_measurable _ _ _ _ _ _).aestronglyMeasurable
  · intro s
    exact Filter.Eventually.of_forall fun u => by
      rw [e,chartDensity,norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _)),←one_div]
      apply div_le_div_of_nonneg_right _ (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _))
      apply (sq_le_one_iff₀ (norm_nonneg _)).mp
      rw [←normSq_eq_norm_sq,eprlIntegrand_normSq]
      exact pow_le_one₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..))
        (wedgeRatio_le_one (transport_ne_zero X (chart_ne u)) (transport_ne_zero Y (chart_ne u)) (ux s) (uy s))
  · exact frame_pair_integrable X Y
  · apply Filter.Eventually.of_forall
    intro u
    let a := transport X (chart u)
    let b := transport Y (chart u)
    have hξ : Continuous (fun s => herm a (xi s)) := by
      unfold herm
      exact (continuous_const.mul hx.fst).add (continuous_const.mul hx.snd)
    have hη : Continuous (fun s => herm (antipode (eta s)) b) := by
      simp only [herm,antipode,map_neg,conj_conj]
      exact ((hy.snd.neg).mul continuous_const).add (hy.fst.mul continuous_const)
    have hph : Continuous (fun s => exp (↑((γ s * (n/2:ℝ)) * Real.log (sizeSq b/sizeSq a))*I)) :=
      continuous_exp.comp ((continuous_ofReal.comp ((hg.mul_const _).mul_const _)).mul_const _)
    change Continuous (fun s => (exp (↑((γ s * (n/2:ℝ)) * Real.log (sizeSq b/sizeSq a))*I) *
      ((herm a (xi s)*herm (antipode (eta s)) b)/(Real.sqrt (sizeSq a * sizeSq b):ℝ))^n)/
      (↑(sizeSq a * sizeSq b):ℂ))
    exact (hph.mul (((hξ.mul hη).div_const _).pow n)).div_const _

theorem propagator_param_continuous {γ : P→ℝ} {D : P→Boundary} (D₀ : Boundary) (G : Fin 4→Frame)
    (hg : Continuous γ) (hn : ∀ s e,(D s).twoSpin e=D₀.twoSpin e)
    (hx : ∀ e,Continuous (fun s => (D s).source e))
    (hy : ∀ e,Continuous (fun s => (D s).sink e)) (e : Face) :
    Continuous (fun s => propagator (γ s) (D s) G e) := by
  simp only [propagator,weightedFace,integral_const_mul,hn]
  exact ((coherentPhase_continuous.comp hg).mul continuous_const).mul
    (chart_integral_continuous _ _ _ hg (hx e) (hy e) (fun s => (D s).source_norm e) (fun s => (D s).sink_norm e))

theorem vertex_param_continuous {γ : P→ℝ} {D : P→Boundary} (D₀ : Boundary) (crossings : ℕ)
    (hg : Continuous γ) (hn : ∀ s e,(D s).twoSpin e=D₀.twoSpin e)
    (hx : ∀ e,Continuous (fun s => (D s).source e))
    (hy : ∀ e,Continuous (fun s => (D s).sink e)) :
    Continuous (fun s => finiteVertex (γ s) (D s) crossings) := by
  unfold finiteVertex vertexAmplitude
  apply continuous_const.mul
  apply continuous_of_dominated (bound := gammaEnvelope D₀)
  · exact fun s => (vertex_absolutely_convergent (γ s) (D s)).aestronglyMeasurable
  · exact fun s => Filter.Eventually.of_forall (uniform_envelope (γ s) (D s) D₀ (hn s))
  · exact gammaEnvelope_integrable D₀
  · exact Filter.Eventually.of_forall fun G => continuous_finsetProd _
      (fun e _ => propagator_param_continuous D₀ G hg hn hx hy e)

#print axioms spin_dimension_cancels
#print axioms vertex_param_continuous
end
end LQG.SpinFoam
