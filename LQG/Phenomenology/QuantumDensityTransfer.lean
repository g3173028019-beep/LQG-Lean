import LQG.Phenomenology.QuantumDensityBand

/-! # ℓ¹ control on the volume-lattice transfer equation
At an interior band energy the free solutions have two unit phases.
The true Jacobi hopping defect has a summable, explicit telescoping
majorant. In either phase coordinate a square-summable solution must
therefore be smaller than a vanishing multiple of its own tail bound.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Filter
open scoped Topology
noncomputable section

def defectBudget (j:ℕ):ℝ:=2*(tailBudget j+tailBudget (j+1))

theorem budget_pos (n:ℕ):0≤tailBudget n:=by unfold tailBudget;positivity

theorem defect_linear (n:ℕ):defect n≤2*(tailBudget n-tailBudget (n+1)):=by
  have ht:tailBudget n-tailBudget (n+1)=1/(64*((n:ℝ)+1)*((n:ℝ)+2)):=by
    unfold tailBudget;push_cast
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity];ring
  rw [ht];unfold defect
  nlinarith [hopping_square n,sq_nonneg (hopping n-1/4)]

theorem budget_step (n:ℕ):defect n+defect (n+1)≤defectBudget n-defectBudget (n+1):=by
  unfold defectBudget;linarith [defect_linear n,defect_linear (n+1)]

theorem budget_antitone:Antitone defectBudget:=antitone_nat_of_succ_le (fun n=>by
  linarith [budget_step n,(defect_bounds n).1,(defect_bounds (n+1)).1])

theorem budget_zero:Tendsto defectBudget atTop (𝓝 0):=by
  have ht:Tendsto tailBudget atTop (𝓝 0):=by
    have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds
    exact h.const_div_atTop (1/64:ℝ)
  change Tendsto (fun n:ℕ=>2*(tailBudget n+tailBudget (n+1))) atTop (𝓝 0)
  simpa only [defectBudget,Function.comp_apply,add_zero,mul_zero] using ((ht.add (ht.comp (tendsto_add_atTop_nat 1))).const_mul (2:ℝ))

def phaseCoord (w:ℂ) (f:Hilb) (n:ℕ):ℂ:=f (n+1)-w*f n
def phaseError (z:ℂ) (f:Hilb) (n:ℕ):ℂ:=f (n+2)-(z+z⁻¹)*f (n+1)+f n

theorem state_norm_zero (f:Hilb):Tendsto (fun n=>‖f n‖) atTop (𝓝 0):=by
  have h:=(hilb_summable f).tendsto_atTop_zero.sqrt
  simpa only [mag_norm,sqrt_sq (norm_nonneg _),sqrt_zero] using h

theorem phaseCoord_zero (w:ℂ) (f:Hilb):
    Tendsto (fun n=>‖phaseCoord w f n‖) atTop (𝓝 0):=by
  have ht:Tendsto (fun n=>f n) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (state_norm_zero f)
  simpa only [phaseCoord,Function.comp_apply,mul_zero,sub_zero,norm_zero] using
    ((ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_mul w)).norm

theorem transfer_error {z:ℂ} {f:Hilb} (he:dimensionlessDensity f=band z • f) (n:ℕ):
    phaseError z f n= -4*(defect n:ℂ)*f n-4*(defect (n+1):ℂ)*f (n+2):=by
  have hh:=congrArg (fun q:Hilb=>q (n+1)) he
  change dimensionlessDensity f (n+1)=band z*f (n+1) at hh
  rw [interior_row,band] at hh
  unfold phaseError defect;push_cast
  linear_combination -4*hh

theorem transfer_norm {z:ℂ} {f:Hilb} (he:dimensionlessDensity f=band z • f)
    (n:ℕ) {C:ℝ} (h₀:‖f n‖≤C) (h₂:‖f (n+2)‖≤C):
    ‖phaseError z f n‖≤4*C*(defectBudget n-defectBudget (n+1)):=by
  rw [transfer_error he]
  calc
    _≤‖-4*(defect n:ℂ)*f n‖+‖4*(defect (n+1):ℂ)*f (n+2)‖:=norm_sub_le _ _
    _≤4*defect n*C+4*defect (n+1)*C:=by
      simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (defect_bounds _).1]
      norm_num
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity [(defect_bounds n).1]))
        (mul_le_mul_of_nonneg_left h₂ (by positivity [(defect_bounds (n+1)).1]))
    _≤_:=by
      calc
        _=4*C*(defect n+defect (n+1)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (budget_step n) (by positivity [(norm_nonneg _).trans h₀])

theorem phase_step {w z:ℂ} (hw:‖w‖=1) (hs:w+w⁻¹=z+z⁻¹) (f:Hilb) (n:ℕ):
    ‖phaseCoord w f n‖≤‖phaseCoord w f (n+1)‖+‖phaseError z f n‖:=by
  have hn:w≠0:=by intro hh;rw [hh,norm_zero] at hw;norm_num at hw
  have he:w⁻¹*phaseCoord w f n = phaseCoord w f (n+1)-phaseError z f n:=by
    unfold phaseCoord phaseError;rw [←hs];field_simp;ring
  calc
    _=‖w⁻¹*phaseCoord w f n‖:=by rw [norm_mul,norm_inv,hw,inv_one,one_mul]
    _≤_:=he ▸ norm_sub_le _ _

theorem tail_coord {z w:ℂ} {f:Hilb} (he:dimensionlessDensity f=band z • f)
    (hw:‖w‖=1) (hs:w+w⁻¹=z+z⁻¹) {J:ℕ} {C:ℝ} (hC:∀n,J≤n→‖f n‖≤C):
    ‖phaseCoord w f J‖≤4*C*defectBudget J:=by
  let F:=fun n=>‖phaseCoord w f (J+n)‖-4*C*defectBudget (J+n)
  have hM:Monotone F:=monotone_nat_of_le_succ (fun n=>by
    dsimp only [F];rw [←Nat.add_assoc];nlinarith only [phase_step hw hs f (J+n),
      transfer_norm he (J+n) (hC _ (by omega)) (hC _ (by omega))])
  have hL:Tendsto F atTop (𝓝 0):=by
    have hJ:Tendsto (fun n:ℕ=>J+n) atTop atTop:=by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat J
    simpa only [F,Function.comp_apply,mul_zero,sub_zero] using
      ((phaseCoord_zero w f).comp hJ).sub ((budget_zero.comp hJ).const_mul (4*C))
  have h:F 0≤0:=ge_of_tendsto hL (Eventually.of_forall (fun n=>hM (Nat.zero_le n)))
  dsimp only [F,Nat.add_zero] at h;linarith

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.tail_coord
