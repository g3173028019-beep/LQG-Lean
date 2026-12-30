import LQG.SpinFoam.PortUnitarySeries
import LQG.SpinFoam.RelativeEnvelope

/-! An actual homogeneous wavefunction in the L²(ℂ) carrier of the Lorentzian
principal series. Its two-frame pointwise product is the native coherent face
density, including its complex boost phase, not just its norm or Casimirs. -/
namespace LQG.SpinFoam
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

def phaseWeight (p A : ℝ) : ℂ := Complex.exp (↑(p*Real.log A)*I)/(A:ℂ)
def spinFraction (xi z : Spinor) : ℂ := herm xi z / (Real.sqrt (sizeSq z):ℝ)
def cohWave (n : ℕ) (p : ℝ) (xi z : Spinor) : ℂ := phaseWeight p (sizeSq z) * spinFraction xi z ^ n

theorem phaseWeight_cocycle (p : ℝ) {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    phaseWeight p (A*B) = phaseWeight p A * phaseWeight p B := by
  unfold phaseWeight
  rw [Real.log_mul hA.ne' hB.ne',mul_add,ofReal_add,add_mul,exp_add]
  simp only [ofReal_mul,mul_div_mul_comm]

theorem phaseWeight_cross (p : ℝ) {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    conj (phaseWeight p A)*phaseWeight p B =
      Complex.exp (↑(p*Real.log (B/A))*I) / ((A*B:ℝ):ℂ) := by
  unfold phaseWeight
  rw [map_div₀,←Complex.exp_conj,map_mul,conj_ofReal,conj_I,conj_ofReal,div_mul_div_comm,
    ← exp_add,Real.log_div hB.ne' hA.ne',mul_sub,ofReal_sub,ofReal_mul]
  congr 2 <;> push_cast <;> ring

theorem cohWave_product (n : ℕ) (p : ℝ) (xi eta : Spinor) {a b : Spinor}
    (ha : a≠(0,0)) (hb : b≠(0,0)) :
    conj (cohWave n p xi a)*cohWave n p (antipode eta) b =
      coherentKernel n p a b xi eta/((sizeSq a*sizeSq b:ℝ):ℂ) := by
  have angularEq : conj (spinFraction xi a)*spinFraction (antipode eta) b=angular a b xi eta := by
    unfold spinFraction angular
    rw [map_div₀,conj_ofReal,← herm_swap,div_mul_div_comm,Real.sqrt_mul (sizeSq_nonneg _),ofReal_mul]
  unfold cohWave
  rw [map_mul,map_pow]
  calc
    _ = (conj (phaseWeight p (sizeSq a))*phaseWeight p (sizeSq b))*
        (conj (spinFraction xi a)*spinFraction (antipode eta) b)^n := by rw [mul_pow];ring
    _ = _ := by
      rw [phaseWeight_cross p (sizeSq_pos ha) (sizeSq_pos hb),angularEq,coherentKernel]
      ring

theorem spinFraction_norm_le {xi a : Spinor} (hx : sizeSq xi=1) (ha : a≠(0,0)) :
    ‖spinFraction xi a‖ ≤ 1 := by
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq,spinFraction,normSq_div,normSq_ofReal,Real.mul_self_sqrt (sizeSq_nonneg _),
    herm_swap xi a,normSq_conj]
  exact projection_le_one ha hx

theorem cohWave_estimate (n : ℕ) (p : ℝ) {xi z : Spinor} (hx : sizeSq xi=1) (hz : z≠(0,0)) :
    ‖cohWave n p xi z‖ ≤ (sizeSq z)⁻¹ := by
  rw [cohWave,norm_mul,norm_pow,phaseWeight,norm_div,norm_exp_ofReal_mul_I,
    norm_real,Real.norm_eq_abs,abs_of_pos (sizeSq_pos hz),one_div]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sizeSq_nonneg _))
    (pow_le_one₀ (norm_nonneg _) (spinFraction_norm_le hx hz))

theorem wave_memLp (n : ℕ) (p : ℝ) {xi : Spinor} (hx : sizeSq xi=1) :
    MemLp (fun u : ℂ => cohWave n p xi (chart u)) 2 volume := by
  have hm : Measurable (fun u : ℂ => cohWave n p xi (chart u)) := by
    unfold cohWave phaseWeight spinFraction herm sizeSq chart
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have hI : Integrable (fun u : ℂ => ((sizeSq (chart u))^2)⁻¹) := by
    have e (u : ℂ) : ((sizeSq (chart u))^2)⁻¹ = pairMass 1 1 u := by
      simp only [pairMass,← frame_length_form]
      rw [unitChartSize,chart_size,sq]
    simpa only [funext e] using frame_pair_integrable 1 1
  refine hI.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_of_nonneg (sq_nonneg _),← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (cohWave_estimate n p hx (chart_ne _)) 2

def coherentVector (n : ℕ) (p : ℝ) (xi : Spinor) (hx : sizeSq xi=1) : LightlikePort.L2C :=
  (wave_memLp n p hx).toLp _

#print axioms cohWave_product
#print axioms wave_memLp
end
end LQG.SpinFoam
