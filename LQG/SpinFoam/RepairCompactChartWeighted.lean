import LQG.SpinFoam.RepairCompactChartMeasure
import LQG.SpinFoam.RepairCompactChartSection

/-! The original homogeneous principal wave normalization transported
to the actual compact Haar carrier, now using the proved exact
projective chart measure. This is a real linear isometry between
the two actual L² spaces, not an assumed measure-space isomorphism. -/
noncomputable section
namespace LQG.SpinFoam.CompactChartMeasure
open MeasureTheory Complex Matrix Set Filter
open LQG.Kinematics.Graph LQG.SpinFoam
open LQG.SpinFoam.CompactCarrier
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 250000

abbrev Plane := Lp ℂ 2 (volume:Measure ℂ)
def liftWeight (n:ℕ) (p:ℝ) (g:SU2) : ℂ :=
  unitPhase g^n * (Real.sqrt Real.pi:ℝ) / phaseWeight p (1+‖coord g‖^2)

theorem liftWeight_measurable (n:ℕ) (p:ℝ) : Measurable (liftWeight n p) := by
  have hg : Measurable (fun g:SU2=>g.val 0 0) :=
    (continuous_subtypeVal.matrix_elem (0:Fin 2) (0:Fin 2)).measurable
  have hU : Measurable unitPhase := hg.div (Complex.continuous_ofReal.measurable.comp hg.norm)
  have hC := coord_measurable
  unfold liftWeight phaseWeight
  fun_prop

theorem liftWeight_norm_sq (n:ℕ) (p:ℝ) (g:SU2) (hg:g.val 0 0≠0) :
    ‖liftWeight n p g‖^2=(densityReal (coord g))⁻¹ := by
  have hU : ‖unitPhase g‖=1 := unitPhase_norm g hg
  let a:=1+‖coord g‖^2
  have ha:0<a := by unfold a;positivity
  have hw:‖phaseWeight p a‖=a⁻¹ := by
    unfold phaseWeight
    rw [norm_div,norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg ha.le,one_div]
  unfold liftWeight
  change ‖unitPhase g^n*(Real.sqrt Real.pi:ℝ)/phaseWeight p a‖^2=_
  rw [norm_div,norm_mul,norm_pow,hU,one_pow,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),hw,div_inv_eq_mul,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  unfold densityReal
  rw [inv_inv]

theorem liftWeight_enorm_sq (n:ℕ) (p:ℝ) (g:SU2) (hg:g.val 0 0≠0) :
    ‖liftWeight n p g‖ₑ^(2:ℝ)=(density (coord g))⁻¹ := by
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two,liftWeight_norm_sq n p g hg,density,ENNReal.ofReal_inv_of_pos (densityReal_pos _)]

theorem chart_quasiPreserving : QuasiMeasurePreserving coord H (volume:Measure ℂ) :=
  ⟨coord_measurable.aemeasurable,by rw [actual_chart_measurePreserving.map_eq];exact withDensity_absolutelyContinuous _ _⟩

/-- Exact original weight, including phase and inverse projective
Jacobian, makes the plane-to-compact pullback a norm identity. -/
theorem actual_weighted_lintegral (n:ℕ) (p:ℝ) (f:Plane) :
    (∫⁻ g:SU2,‖liftWeight n p g*f (coord g)‖ₑ^(2:ℝ) ∂H)=
      ∫⁻ z:ℂ,‖f z‖ₑ^(2:ℝ) := by
  have hf:= (Lp.aestronglyMeasurable f).aemeasurable
  have hpow : AEMeasurable (fun z:ℂ=>‖f z‖ₑ^(2:ℝ)) volume := (Lp.aestronglyMeasurable f).eNorm.pow_const (2:ℝ)
  have hdenInv : Measurable (fun z:ℂ=>(density z)⁻¹) := density_measurable.inv
  have hQ : AEMeasurable (fun z:ℂ=>(density z)⁻¹*‖f z‖ₑ^(2:ℝ)) volume :=
    hdenInv.aemeasurable.mul hpow
  have hQmap : AEMeasurable (fun z:ℂ=>(density z)⁻¹*‖f z‖ₑ^(2:ℝ)) (H.map coord) := by
    rw [actual_chart_measurePreserving.map_eq]
    exact hQ.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _=∫⁻ g:SU2,(density (coord g))⁻¹*‖f (coord g)‖ₑ^(2:ℝ) ∂H := by
      apply lintegral_congr_ae
      filter_upwards [chart_pole_null] with g hg
      rw [enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,liftWeight_enorm_sq n p g hg]
    _=∫⁻ z:ℂ,(density z)⁻¹*‖f z‖ₑ^(2:ℝ) ∂(H.map coord) :=
      (lintegral_map' hQmap coord_measurable.aemeasurable).symm
    _=∫⁻ z:ℂ,density z*((density z)⁻¹*‖f z‖ₑ^(2:ℝ)) := by
      rw [actual_chart_measurePreserving.map_eq,planeMeasure,
        lintegral_withDensity_eq_lintegral_mul₀ density_measurable.aemeasurable hQ]
      rfl
    _=_ := by
      apply lintegral_congr
      intro z
      rw [←mul_assoc,ENNReal.mul_inv_cancel
        (by unfold density;exact ENNReal.ofReal_ne_zero_iff.mpr (densityReal_pos z))
        (by unfold density;exact ENNReal.ofReal_ne_top),one_mul]

theorem weighted_aestronglyMeasurable (n:ℕ) (p:ℝ) (f:Plane) :
    AEStronglyMeasurable (fun g=>liftWeight n p g*f (coord g)) H :=
  (liftWeight_measurable n p).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving chart_quasiPreserving)

theorem weighted_memLp (n:ℕ) (p:ℝ) (f:Plane) :
    MemLp (fun g=>liftWeight n p g*f (coord g)) 2 H := by
  have hF:=weighted_aestronglyMeasurable n p f
  have he : eLpNorm (fun g=>liftWeight n p g*f (coord g)) 2 H=eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat]
    rw [actual_weighted_lintegral n p f]
  rw [memLp_iff,inhmgELpNorm_eq_eLpNorm (by norm_num),he]
  exact Lp.eLpNorm_lt_top f

def planeToCompact (n:ℕ) (p:ℝ) : Plane→ₗᵢ[ℂ]Hilbert where
  toFun f := (weighted_memLp n p f).toLp _
  map_add' f f' := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.symm ((Lp.coeFn_add _ _).trans ?_)
    have h1:=MemLp.coeFn_toLp (weighted_memLp n p f)
    have h2:=MemLp.coeFn_toLp (weighted_memLp n p f')
    have h3:=chart_quasiPreserving.ae_eq_comp (Lp.coeFn_add f f')
    filter_upwards [h1,h2,h3] with g hg1 hg2 hg3
    simp only [Pi.add_apply,Function.comp_apply] at hg1 hg2 hg3 ⊢
    rw [hg1,hg2,hg3,mul_add]
  map_smul' a f := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans ?_
    refine EventuallyEq.symm ((Lp.coeFn_smul _ _).trans ?_)
    have h1:=MemLp.coeFn_toLp (weighted_memLp n p f)
    have h3:=chart_quasiPreserving.ae_eq_comp (Lp.coeFn_smul a f)
    filter_upwards [h1,h3] with g hg1 hg3
    simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,RingHom.id_apply] at hg1 hg3 ⊢
    rw [hg1,hg3];ring
  norm_map' f := by
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [Lp.norm_toLp,Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (weighted_aestronglyMeasurable n p f),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat]
    rw [actual_weighted_lintegral n p f]

theorem planeToCompact_ae (n:ℕ) (p:ℝ) (f:Plane) :
    planeToCompact n p f=ᵐ[H] fun g=>liftWeight n p g*f (coord g) :=
  MemLp.coeFn_toLp (weighted_memLp n p f)

#print axioms actual_weighted_lintegral
#print axioms planeToCompact
end LQG.SpinFoam.CompactChartMeasure
