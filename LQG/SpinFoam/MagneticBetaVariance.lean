import LQG.SpinFoam.CenteredBoostPhase

/-! Exact centered variance of the actual radial magnetic beta law.
It is bounded by 1/(n+3) for every weight, the ingredient that removes
the spurious n² dephasing estimate in the shrinking identity layer. -/
namespace LQG.SpinFoam.Magnetic
open Real Set MeasureTheory LQG.Continuum.BoostJet
noncomputable section

def magneticCenter(n k:ℕ)(hk:k ≤ n):Polar:=
  ⟨((n:ℝ)-2*k)/((n:ℝ)+2),by
    have d:0 < (n:ℝ)+2:=by positivity
    have h:(k:ℝ) ≤ n:=by exact_mod_cast hk
    constructor
    · rw [le_div_iff₀ d];linarith
    · rw [div_le_iff₀ d];linarith [Nat.cast_nonneg k (α:=ℝ)]⟩

def centeredSquare(n k:ℕ)(hk:k ≤ n)(t:ℝ):ℝ:=base n k t*((LQG.Continuum.BoostJet.angular t).val-(magneticCenter n k hk).val)^2

theorem raw_moment_int {n k:ℕ}(hk:k ≤ n)(j:ℕ):IntegrableOn (fun t=>base n k t*(LQG.Continuum.BoostJet.angular t).val^j) (Ioi (0:ℝ)):=by
  let M:=((angular_continuous.subtypeVal).pow j).measurable
  apply (base_int hk).norm.mono' (((base_int hk).aestronglyMeasurable).mul M.aestronglyMeasurable)
  filter_upwards;intro t
  change ‖base n k t*(LQG.Continuum.BoostJet.angular t).val^j‖ ≤ ‖base n k t‖
  rw [norm_mul,norm_pow,Real.norm_eq_abs (LQG.Continuum.BoostJet.angular t).val]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (LQG.Continuum.BoostJet.angular t).property)) (norm_nonneg _)).trans_eq (mul_one _)

theorem centered_square_int {n k:ℕ}(hk:k ≤ n):IntegrableOn (centeredSquare n k hk) (Ioi (0:ℝ)):=by
  let a:ℝ:=(magneticCenter n k hk).val
  have e(t:ℝ):centeredSquare n k hk t=base n k t*(LQG.Continuum.BoostJet.angular t).val^2-(2*a)*(base n k t*(LQG.Continuum.BoostJet.angular t).val^1)+a^2*base n k t:=by
    unfold centeredSquare;dsimp [a];ring
  simp_rw [show centeredSquare n k hk=(fun t=>base n k t*(LQG.Continuum.BoostJet.angular t).val^2-(2*a)*(base n k t*(LQG.Continuum.BoostJet.angular t).val^1)+a^2*base n k t) from funext e]
  exact ((raw_moment_int hk 2).sub ((raw_moment_int hk 1).const_mul (2*a))).add ((base_int hk).const_mul (a^2))

theorem centered_variance {n k:ℕ}(hk:k ≤ n):
   ((n:ℝ)+1)*(∫t in Ioi (0:ℝ),centeredSquare n k hk t)=(1-(magneticCenter n k hk).val^2)/((n:ℝ)+3):=by
  let a:ℝ:=(magneticCenter n k hk).val
  have e(t:ℝ):centeredSquare n k hk t=base n k t*(LQG.Continuum.BoostJet.angular t).val^2-(2*a)*(base n k t*(LQG.Continuum.BoostJet.angular t).val^1)+a^2*base n k t:=by
    unfold centeredSquare;dsimp [a];ring
  have b:((n:ℝ)+1)*∫t in Ioi (0:ℝ),base n k t=1:=by simpa [moment,momentDensity] using moment_zero hk
  have j:Integrable (fun t=>base n k t*(LQG.Continuum.BoostJet.angular t).val^2-2*a*(base n k t*(LQG.Continuum.BoostJet.angular t).val^1)) (volume.restrict (Ioi (0:ℝ))):=by
    simpa only [IntegrableOn,Pi.sub_def] using ((raw_moment_int hk 2).sub ((raw_moment_int hk 1).const_mul (2*a)))
  simp_rw [e]
  rw [integral_add j ((base_int hk).const_mul (a^2)),
      integral_sub (μ:=volume.restrict (Ioi (0:ℝ))) (raw_moment_int hk 2) ((raw_moment_int hk 1).const_mul _),integral_const_mul,integral_const_mul]
  have comp: ((n:ℝ)+1)*((∫t in Ioi (0:ℝ),base n k t*(LQG.Continuum.BoostJet.angular t).val^2)-(2*a)*(∫t in Ioi (0:ℝ),base n k t*(LQG.Continuum.BoostJet.angular t).val^1)+a^2*(∫t in Ioi (0:ℝ),base n k t))=
     rawMoment n k 2-(2*a)*rawMoment n k 1+a^2:=by unfold rawMoment;linear_combination a^2*b
  rw [comp,angular_mean hk,angular_square hk];dsimp [a,magneticCenter];field_simp;ring

#print axioms centered_variance
end
end LQG.SpinFoam.Magnetic
