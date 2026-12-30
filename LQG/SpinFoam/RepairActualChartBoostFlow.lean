import LQG.SpinFoam.RepairCompactBoostFlow
import LQG.SpinFoam.RepairCompactBoostDegree
import LQG.SpinFoam.RepairHigherGreenTrace
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.CompactCarrierChart LQG.SpinFoam.LightlikePort
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 240000

lemma radius_sq(z:ℂ):radius z^2=1+‖z‖^2:=Real.sq_sqrt (by positivity)
def shiftedChart(t:ℝ)(z:ℂ):ℂ:=(Real.exp (-t):ℂ)*z

lemma shifted_radius_sq(t:ℝ)(z:ℂ):radius (shiftedChart t z)^2=1+Real.exp (-2*t)*‖z‖^2:=by
  rw [radius_sq,shiftedChart,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mul_pow,←Real.exp_nat_mul]
  ring_nf

theorem actual_compact_chart_mass(t:ℝ)(z:ℂ):
    compactMass (chartLift z) t=Real.exp t*radius (shiftedChart t z)^2/radius z^2:=by
  unfold compactMass chartLift Edge.lift chartUnit
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    normSq_div,normSq_one,normSq_ofReal,normSq_eq_norm_sq z]
  rw [shifted_radius_sq]
  have he:Real.exp t*Real.exp (-2*t)=Real.exp (-t):=by rw [←Real.exp_add];congr 1;ring
  field_simp [(radius_pos z).ne']
  have he':Real.exp t*Real.exp (-(t*2))=Real.exp (-t):=by rw [←Real.exp_add];congr 1;ring
  rw [←he']
  ring

theorem actual_compact_chart_sqrt_mass(t:ℝ)(z:ℂ):
    Real.sqrt (compactMass (chartLift z) t)=
      Real.exp (t/2)*radius (shiftedChart t z)/radius z:=by
  let c:=Real.exp (t/2)*radius (shiftedChart t z)/radius z
  have hc:0<c:=div_pos (mul_pos (Real.exp_pos _) (radius_pos _)) (radius_pos _)
  have he:c^2=compactMass (chartLift z) t:=by
    unfold c
    rw [div_pow,mul_pow,←Real.exp_nat_mul,actual_compact_chart_mass]
    ring_nf
  rw [←he,Real.sqrt_sq hc.le]

/-- The normalized true compact boost sends the affine chart z to
the actual affine Möbius chart e^(−t)z. -/
theorem actual_compact_chart_boost(t:ℝ)(z:ℂ):
    boostUnit (chartLift z) t=chartUnit (shiftedChart t z):=by
  have hz:(radius z:ℂ)≠0:=by exact_mod_cast (radius_pos z).ne'
  have hz':(radius (shiftedChart t z):ℂ)≠0:=by exact_mod_cast (radius_pos (shiftedChart t z)).ne'
  have he:(Real.exp (t/2):ℂ)≠0:=by exact_mod_cast (Real.exp_pos (t/2)).ne'
  have h:(Real.exp (-(t/2)):ℂ)=(Real.exp (-t):ℂ)*(Real.exp (t/2):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.exp_add];congr 1;ring
  unfold boostUnit
  rw [actual_compact_chart_sqrt_mass]
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  apply Prod.ext
  · change ((Real.exp (t/2):ℝ):ℂ)*(1/(radius z:ℂ)) /
       (((Real.exp (t/2):ℝ):ℂ)*(radius (shiftedChart t z):ℂ)/(radius z:ℂ)) =
       1/(radius (shiftedChart t z):ℂ)
    field_simp [hz,hz',he]
  · change ((Real.exp (-(t/2)):ℝ):ℂ)*(z/(radius z:ℂ)) /
       (((Real.exp (t/2):ℝ):ℂ)*(radius (shiftedChart t z):ℂ)/(radius z:ℂ)) =
       shiftedChart t z/(radius (shiftedChart t z):ℂ)
    rw [h]
    change _=((Real.exp (-t):ℂ)*z)/(radius (shiftedChart t z):ℂ)
    field_simp [hz,hz',he] <;> ring

lemma spinMat_smul_local(l:ℕ)(c:ℂ)(G:Matrix (Fin 2) (Fin 2) ℂ):
    Lightlike.SU2.spinMat l (c • G)=c^l • Lightlike.SU2.spinMat l G:=by
  have hk:Lightlike.SU2.kron l (c • G)=c^l • Lightlike.SU2.kron l G:=by
    ext i j
    simp only [Lightlike.SU2.kron_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold Lightlike.SU2.spinMat
  rw [hk,Matrix.mul_smul,Matrix.smul_mul]

theorem actual_compact_chart_raw_column(l:ℕ)(i j:I l)(t:ℝ)(z:ℂ):
    Lightlike.SU2.spinMat l (rawBoost (chartLift z) t) i j=
    ((Real.sqrt (compactMass (chartLift z) t):ℝ):ℂ)^l *
       D l (chartLift (shiftedChart t z)) i j:=by
  rw [rawBoost_true_compact,spinMat_smul_local]
  have h:Edge.lift (boostUnit (chartLift z) t) (boostUnit_unit (chartLift z) t)=chartLift (shiftedChart t z):=by
    apply Subtype.ext
    have e:=actual_compact_chart_boost t z
    exact congrArg (fun u:Spinor=>!![u.1,-star u.2;u.2,star u.1]) e
  rw [h]
  rfl

lemma complex_mass_power(l:ℕ)(p H:ℝ)(hH:0<H):
    ((H:ℂ)^(complexExponent l p))*(((Real.sqrt H:ℝ):ℂ)^l)=phaseWeight p H:=by
  have hs:0<Real.sqrt H:=Real.sqrt_pos.mpr hH
  have hn:(H:ℂ)≠0:=by exact_mod_cast hH.ne'
  have hsc:(Real.sqrt H:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hp:((Real.sqrt H:ℝ):ℂ)^l=Complex.exp ((Real.log H:ℂ)*(l:ℂ)/2):=by
    calc _=(Complex.exp (Complex.log (Real.sqrt H:ℂ)))^l:=by rw [Complex.exp_log hsc]
         _=Complex.exp ((Real.log H:ℂ)*(l:ℂ)/2):=by
           rw [←Complex.exp_nat_mul,←Complex.ofReal_log hs.le,Real.log_sqrt hH.le]
           push_cast
           congr 1 <;> ring
  rw [hp,Complex.cpow_def_of_ne_zero hn,←Complex.ofReal_log hH.le,←Complex.exp_add]
  unfold phaseWeight complexExponent
  calc _=Complex.exp ((p*Real.log H:ℝ)*Complex.I-(Real.log H:ℂ)):=by push_cast;congr 1;ring
       _=_:=by rw [Complex.exp_sub,←Complex.ofReal_exp,Real.exp_log hH]

lemma mult_real_cartan(n:ℕ)(p t:ℝ):
    LightlikePort.mult (n:ℤ) p ((Real.exp (t/2):ℝ):ℂ)=phaseWeight p (Real.exp t):=by
  let c : ℂ := ((Real.exp (t/2):ℝ):ℂ)
  have hc : c ≠ 0 := by unfold c;exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have he : ‖c‖=Real.exp (t/2) := by unfold c;rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hq : normSq c=Real.exp t := by
    rw [normSq_eq_norm_sq,he,←Real.exp_nat_mul]
    ring_nf
  rw [←hq,norm_phaseWeight_eq_cpow p hc]
  unfold LightlikePort.mult
  rw [he]
  change _ * (c/c)^(n:ℤ)=_
  rw [div_self hc,_root_.one_zpow,mul_one]

/-- The actual plane chart principal boost is exactly the compact
normalized polynomial flow used in the derivative calculation,
with the original homogeneous phase. -/
theorem actual_chart_flow(l n:ℕ)(p t:ℝ)(i j:I l)(z:ℂ):
    mult (n:ℤ) p ((Real.exp (t/2):ℝ):ℂ)*rawColumn l p i j (shiftedChart t z)=
      phaseWeight p (1+‖z‖^2)*compactBoostColumn l p (chartLift z) i j t:=by
  unfold compactBoostColumn rawColumn
  rw [actual_compact_chart_raw_column,mult_real_cartan]
  have hA:0<1+‖z‖^2:=by positivity
  have hA':0<1+‖shiftedChart t z‖^2:=by positivity
  rw [←mul_assoc,←phaseWeight_cocycle p (Real.exp_pos _) hA']
  have H:0<compactMass (chartLift z) t:=compactMass_pos _ _
  have hmass:Real.exp t*(1+‖shiftedChart t z‖^2)=(1+‖z‖^2)*compactMass (chartLift z) t:=by
    rw [actual_compact_chart_mass,radius_sq,radius_sq]
    field_simp
  rw [hmass,phaseWeight_cocycle p hA H]
  rw [←complex_mass_power l p _ H]
  ring

#print axioms actual_compact_chart_boost
#print axioms actual_chart_flow
end
end LQG.SpinFoam.CompactBoostDerivative
