import LQG.SpinFoam.RepairActualBoostCompactBridge
import LQG.SpinFoam.RepairCompactCarrierLeftK
namespace LQG.SpinFoam.CompactChartMeasure
open Complex Matrix MeasureTheory Filter
open LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.LightlikePort
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactCarrierChart
open scoped Matrix ComplexConjugate
noncomputable section

lemma liftWeight_as_mult (n:ℕ) (p:ℝ) (g:SU2) (hg:g.val 0 0≠0) :
    liftWeight n p g=(Real.sqrt Real.pi:ℂ)*mult (n:ℤ) p (g.val 0 0) := by
  let a := g.val 0 0
  let A : ℝ := 1+‖coord g‖^2
  have hA : 0<A := by unfold A; positivity
  have ha : 0<normSq a := normSq_pos.mpr hg
  have hrad := coord_radius_exact g hg
  have hsq : A*normSq a=1 := by
    have h : A=radius (coord g)^2 := (Real.sq_sqrt hA.le).symm
    rw [h,hrad,normSq_eq_norm_sq,inv_pow,inv_mul_cancel₀]
    exact pow_ne_zero _ (norm_pos_iff.mpr hg).ne'
  have hprod : phaseWeight p A * phaseWeight p (normSq a)=1 := by
    rw [←phaseWeight_cocycle p hA ha,hsq]
    simp [phaseWeight]
  have hAn : phaseWeight p A≠0 := by
    unfold phaseWeight
    exact div_ne_zero (exp_ne_zero _) (by exact_mod_cast hA.ne')
  have h : (phaseWeight p A)⁻¹=phaseWeight p (normSq a) := by
    apply (inv_eq_of_mul_eq_one_right hprod)
  unfold liftWeight mult unitPhase
  change _ / phaseWeight p A = _
  rw [zpow_natCast,←norm_phaseWeight_eq_cpow p hg,div_eq_mul_inv,h]
  ring

lemma rotation_den_mul (U g:SU2) (hg:g.val 0 0≠0) :
    den (mirrorFrame (embed U)) (coord g)*g.val 0 0=(U⁻¹*g).val 0 0 := by
  have hinv : (U⁻¹:SU2).val=U.valᴴ := rfl
  change _ = ((U⁻¹:SU2).val*g.val) 0 0
  rw [hinv]
  simp [den,mirrorFrame,SL2C.coe_ofSU2,coord,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  field_simp [hg] <;> ring

lemma rotation_num_mul (U g:SU2) (hg:g.val 0 0≠0) :
    num (mirrorFrame (embed U)) (coord g)*g.val 0 0=(U⁻¹*g).val 1 0 := by
  have hinv : (U⁻¹:SU2).val=U.valᴴ := rfl
  change _ = ((U⁻¹:SU2).val*g.val) 1 0
  rw [hinv]
  simp [num,mirrorFrame,SL2C.coe_ofSU2,coord,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  field_simp [hg] <;> ring

lemma rotation_coord (U g:SU2) (hg:g.val 0 0≠0) (hh:(U⁻¹*g).val 0 0≠0) :
    coord (U⁻¹*g)=mob (mirrorFrame (embed U)) (coord g) := by
  have hd := rotation_den_mul U g hg
  have hn := rotation_num_mul U g hg
  have hdn : den (mirrorFrame (embed U)) (coord g)≠0 := by
    intro e; rw [e,zero_mul] at hd; exact hh hd.symm
  change (U⁻¹*g).val 1 0/(U⁻¹*g).val 0 0=
    num (mirrorFrame (embed U)) (coord g)/den (mirrorFrame (embed U)) (coord g)
  rw [←hd,←hn]
  field_simp [hg,hdn] <;> ring

lemma rotation_weight (n:ℕ) (p:ℝ) (U g:SU2) (hg:g.val 0 0≠0)
    (hh:(U⁻¹*g).val 0 0≠0) :
    liftWeight n p g*mult (n:ℤ) p (den (mirrorFrame (embed U)) (coord g))
      = liftWeight n p (U⁻¹*g) := by
  have hd := rotation_den_mul U g hg
  have hdn : den (mirrorFrame (embed U)) (coord g)≠0 := by
    intro e; rw [e,zero_mul] at hd; exact hh hd.symm
  rw [liftWeight_as_mult n p g hg,liftWeight_as_mult n p (U⁻¹*g) hh,mul_assoc,
    ←mult_mul _ _ hg hdn,mul_comm (g.val 0 0),hd]

/-- Original physical principal-series K rotation, on every plane
L² vector, is exactly the inverse-left Haar action after the proven
measured homogeneous chart identification. -/
theorem actual_compact_rotation_bridge (n:ℕ) (p:ℝ) (U:SU2) (f:Plane) :
    planeToCompact n p (principalSeries (n:ℤ) p (mirrorFrame (embed U)) f)
      = leftK U (planeToCompact n p f) := by
  let X := mirrorFrame (embed U)
  let T := principalSeries (n:ℤ) p X f
  have h1 := planeToCompact_ae n p T
  have h2 := chart_quasiPreserving.ae_eq_comp (coeFn_principalSeries (n:ℤ) p X f)
  have h3 := Lp.coeFn_compMeasurePreserving (planeToCompact n p f)
    (measurePreserving_mul_left H U⁻¹)
  have h4 := (measurePreserving_mul_left H U⁻¹).quasiMeasurePreserving.ae_eq_comp
    (planeToCompact_ae n p f)
  have hPole := (measurePreserving_mul_left H U⁻¹).quasiMeasurePreserving.ae
    chart_pole_null
  apply Lp.ext
  filter_upwards [h1,h2,h3,h4,chart_pole_null,hPole] with g hg1 hg2 hg3 hg4 hg hg'
  change (planeToCompact n p T : Hilbert) g =
    (Lp.compMeasurePreserving (fun u:SU2=>U⁻¹*u) (measurePreserving_mul_left H U⁻¹)
      (planeToCompact n p f):Hilbert) g
  simp only [Function.comp_apply] at hg2 hg3 hg4
  rw [hg1,hg3]
  rw [hg2,hg4]
  unfold X at *
  rw [←mul_assoc,rotation_weight n p U g hg hg',rotation_coord U g hg hg']

#print axioms actual_compact_rotation_bridge
end
end LQG.SpinFoam.CompactChartMeasure
