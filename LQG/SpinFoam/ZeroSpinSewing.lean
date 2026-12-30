import LQG.SpinFoam.SewnVertexContraction
import LQG.SpinFoam.ZeroSpinGauge

/-! Actual nonzero sewn amplitude: at all-zero labels the full complex
Lorentzian vertex has a fixed overall convention phase at all boundary data.
The positive radial integral survives; no absolute-value/phase confusion. -/
namespace LQG.SpinFoam
open Complex MeasureTheory Set Finset LightlikePort
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

def unitFacePhase (γ : ℝ) : ℂ := coherentPhase γ*(Real.pi:ℝ)
theorem unitFacePhase_norm (γ : ℝ) : ‖unitFacePhase γ‖=1 := by
  rw [unitFacePhase,norm_mul,coherentPhase_norm,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    inv_mul_cancel₀ Real.pi_ne_zero]

def radialVertex (G : Fin 4 → Frame) : ℝ :=
  ∏ e:Face,sphericalBound (coshDist (((fixLast G) e.val.1)⁻¹*(fixLast G) e.val.2))

theorem radialVertex_pos (G : Fin 4→Frame) : 0<radialVertex G :=
  Finset.prod_pos (fun _ _ => sphericalBound_pos _)

theorem zero_groupFace_phase (γ : ℝ) (D : Boundary) (X : Tet→Frame) (e:Face) (h:D.twoSpin e=0) :
    groupFace γ D X e=unitFacePhase γ*(sphericalBound (coshDist ((X e.val.1)⁻¹*X e.val.2)):ℝ) := by
  unfold groupFace unitFacePhase
  rw [h]
  simp only [zero_spin_density,integral_complex_ofReal,frame_pair_radial_mass,Nat.cast_zero,zero_add,
    mul_one,ofReal_mul,mul_assoc]

theorem zero_product_phase (γ : ℝ) (D : Boundary) (hD : ∀ e,D.twoSpin e=0) (G : Fin 4→Frame) :
    (∏ e,propagator γ D G e)=unitFacePhase γ^(Fintype.card Face)*(radialVertex G:ℝ) := by
  simp_rw [←groupFace_fixed,zero_groupFace_phase _ _ _ _ (hD _)]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,radialVertex,ofReal_prod]

theorem zero_vertex_phase (γ : ℝ) (D : Boundary) (hD : ∀ e,D.twoSpin e=0) (c : ℕ) :
    finiteVertex γ D c=((-1:ℂ)^c*unitFacePhase γ^(Fintype.card Face))*(∫ G,radialVertex G ∂gaugeHaar:ℝ) := by
  unfold finiteVertex vertexAmplitude
  simp_rw [zero_product_phase γ D hD]
  rw [integral_const_mul,integral_complex_ofReal,mul_assoc]

theorem radial_integral_positive (γ : ℝ) (D : Boundary) (hD : ∀ e,D.twoSpin e=0) :
    0<∫ G,radialVertex G ∂gaugeHaar := by
  have H := (vertex_absolutely_convergent γ D).norm
  have hh (G : Fin 4→Frame) : ‖∏ e,propagator γ D G e‖=radialVertex G := by
    rw [zero_product_phase γ D hD,norm_mul,norm_pow,unitFacePhase_norm,one_pow,one_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos (radialVertex_pos G)]
  have hI : Integrable radialVertex gaugeHaar := by simpa only [hh] using H
  rw [integral_pos_iff_support_of_nonneg (fun G => (radialVertex_pos G).le) hI]
  have hsup : Function.support radialVertex=Set.univ := Set.eq_univ_iff_forall.mpr (fun G => (radialVertex_pos G).ne')
  rw [hsup]
  have : gaugeHaar.IsHaarMeasure := by unfold gaugeHaar;infer_instance
  exact isOpen_univ.measure_pos gaugeHaar Set.univ_nonempty

theorem zero_vertex_ne_zero (γ : ℝ) (D : Boundary) (hD : ∀ e,D.twoSpin e=0) (c : ℕ) : finiteVertex γ D c≠0 := by
  rw [zero_vertex_phase γ D hD]
  apply mul_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (norm_pos_iff.mp (by rw [unitFacePhase_norm];norm_num)))
  · exact_mod_cast (radial_integral_positive γ D hD).ne'

theorem zero_double_positive (γ : ℝ) (D : Boundary) (hD : ∀ e,D.twoSpin e=0) (c : ℕ) :
    0 < (Edge.sew γ D D c c rfl).re := by
  obtain H|H:=lt_or_eq_of_le (Edge.doubled_nonnegative γ D c)
  · exact H
  exfalso
  have hz : Edge.sew γ D D c c rfl=0 := by
    rw [Edge.doubled,ofReal_eq_zero]
    simpa only [Edge.doubled,ofReal_re] using H.symm
  have hz' := (Edge.doubled_vanishes_iff γ D c).mp hz (fun _=>1)
  let u : Edge.Directions := fun _ => 1
  change finiteVertex γ (Edge.atJoint D u) c=0 at hz'
  exact (zero_vertex_ne_zero γ (Edge.atJoint D u) (fun e => hD e) c) hz'

#print axioms zero_vertex_ne_zero
#print axioms zero_double_positive
end
end LQG.SpinFoam
