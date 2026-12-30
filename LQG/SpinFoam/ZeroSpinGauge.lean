import LQG.SpinFoam.GaugeVolume

/-! Concrete non-vacuity of gauge volume divergence: for ten zero-spin links
the normalized face has positive radial modulus r/sinh r (also at identity).
The four-frame absolute integral is strictly positive and finite, while the
same amplitude's unfixed five-frame absolute integral is infinite. Uses the
chosen continuous zero-spin normalization of the coherent phase. -/
namespace LQG.SpinFoam
open Complex MeasureTheory Set Finset LightlikePort
open scoped ENNReal
noncomputable section

theorem zero_spin_density (γ : ℝ) (X Y : Frame) (xi eta : Spinor) (u : ℂ) :
    chartDensity γ 0 X Y xi eta u=(pairMass X Y u:ℂ) := by
  simp [chartDensity,eprlIntegrand,coherentKernel,pairMass,frame_length_form]

theorem zero_face_modulus (γ : ℝ) (D : Boundary) (X : Tet → Frame) (e : Face) (h : D.twoSpin e=0) :
    ‖groupFace γ D X e‖ = sphericalBound (coshDist ((X e.val.1)⁻¹*(X e.val.2))) := by
  unfold groupFace
  rw [h]
  simp only [zero_spin_density,integral_complex_ofReal,frame_pair_radial_mass,Nat.cast_zero,zero_add,mul_one,
    norm_mul,coherentPhase_norm,norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos Real.pi_pos (sphericalBound_pos _))]
  field_simp
  rw [abs_of_pos Real.pi_pos,abs_of_pos (sphericalBound_pos _)]

theorem zero_fixed_strictly_positive (γ : ℝ) (D : Boundary) (hD : ∀ e, D.twoSpin e=0) :
    0<absFrameIntegral γ D 1 := by
  have : gaugeHaar.IsHaarMeasure := by unfold gaugeHaar; infer_instance
  let F := fun G : Fin 4 → Frame => ∏ e, propagator γ D G e
  have hm : Measurable F := Finset.measurable_prod _ (fun e _ => propagator_measurable γ D e)
  have hn (G : Fin 4 → Frame) : F G≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    rw [←groupFace_fixed]
    apply norm_pos_iff.mp
    rw [zero_face_modulus _ _ _ _ (hD e)]
    exact sphericalBound_pos _
  change 0<∫⁻ G, ‖∏ e, groupFace γ D (fixLast G) e‖ₑ ∂gaugeHaar
  simp_rw [groupFace_fixed]
  change 0 < ∫⁻ G, ‖F G‖ₑ ∂gaugeHaar
  rw [lintegral_pos_iff_support hm.enorm]
  have hsup : Function.support (fun G => ‖F G‖ₑ) = Set.univ := by
    ext G
    simp [Function.mem_support,hn G]
  rw [hsup]
  exact isOpen_univ.measure_pos gaugeHaar Set.univ_nonempty

theorem zero_gauge_divergence (γ : ℝ) (D : Boundary) (hD : ∀ e, D.twoSpin e=0) :
    (0<absFrameIntegral γ D 1 ∧ absFrameIntegral γ D 1<⊤) ∧
    (∫⁻ W, absFrameIntegral γ D W ∂LightlikePort.SL2C.haar)=⊤ :=
  ⟨⟨zero_fixed_strictly_positive γ D hD,fixed_absolute_finite γ D⟩,
    divergence_if_nonzero γ D (zero_fixed_strictly_positive γ D hD).ne'⟩

#print axioms zero_face_modulus
#print axioms zero_gauge_divergence
end
end LQG.SpinFoam
