import LQG.Kinematics.FluxBornMeasure
import LQG.Kinematics.WilsonFluxProbe
/-! The flux Born measure of a gauge-invariant Wilson triangle is exactly
the *uniform* distribution on its 2J+1 magnetic weights, not just a
matching formal characteristic polynomial. The measured flux variance
is J(J+1)/3, although all Gauss-to-Gauss first matrix elements vanish. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Spin SpinAxis Spatial
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
def uniform (j:ℕ) : Measure ℝ :=
  Measure.sum (fun k:I j=>(↑((j+1:ℝ≥0)⁻¹):ℝ≥0∞) • Measure.dirac (PW.magneticWeight j k))
instance uniform_finite (j:ℕ) : IsFiniteMeasure (uniform j) := by
  constructor;rw [uniform,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _=>ENNReal.coe_lt_top)
theorem uniform_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (j:ℕ) (f:ℝ→E): (∫x,f x ∂uniform j)=(j+1:ℝ)⁻¹ • ∑k:I j,f (PW.magneticWeight j k) := by
  rw [uniform,integral_sum_dirac (fun _=>ENNReal.coe_ne_top),tsum_fintype,Finset.smul_sum]
  simp only [ENNReal.coe_toReal,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
theorem char_uniform (j:ℕ) (t:ℝ) :
    charFun (uniform j) t=(∑k:I j,Flux.oscillator (PW.magneticWeight j k) t)/(j+1:ℂ):=by
  have eq:charFun (uniform j) t=∫r,Flux.oscillator r t ∂uniform j:=by
    rw [charFun_apply_real];congr 1;funext r;unfold Flux.oscillator;congr 1;ring
  rw [eq,uniform_integral];simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,div_eq_mul_inv]
  exact mul_comm _ _
theorem born_uniform (z:ℝ) (j:ℕ) (d:Point→Direction) (a:Point→ℝ) (a₀:a (Wilson.p₀ z)=1) (a₂:a (Wilson.p₂ z)=0) :
    Born.measure wall d a (wave z j)=uniform j := by
  apply Measure.ext_of_charFun;funext t;rw [Born.born_character,magnetic_law _ _ _ _ a₀ a₂,char_uniform]

private theorem sums (k:ℕ) :
    (∑i ∈ Finset.range k,(i:ℝ))=(k:ℝ)*(k-1)/2 ∧
    (∑i ∈ Finset.range k,(i:ℝ)^2)=(k:ℝ)*(k-1)*(2*k-1)/6 := by
  induction k with
  | zero=>norm_num
  | succ k ih=>simp only [Finset.sum_range_succ,ih.1,ih.2,Nat.cast_succ];constructor <;> ring
theorem magnetic_moments (j:ℕ) :
    (∫x,x ∂uniform j)=0 ∧ (∫x,x^2 ∂uniform j)=(j:ℝ)*(j+2)/12 := by
  rw [uniform_integral,uniform_integral];simp only [smul_eq_mul]
  have s: (∑k:I j,PW.magneticWeight j k)=0:=by
    unfold PW.magneticWeight;rw [Finset.sum_sub_distrib]
    have rr:(∑i:I j,(i.val:ℝ))=∑i ∈ Finset.range (j+1),(i:ℝ):=Fin.sum_univ_eq_sum_range _ _
    rw [rr,(sums (j+1)).1];simp [I];ring
  have v:(∑k:I j,PW.magneticWeight j k^2)=(j+1:ℝ)*j*(j+2)/12:=by
    have eq(k:I j):PW.magneticWeight j k^2=(j:ℝ)^2/4 - j*(k.val:ℝ) + (k.val:ℝ)^2:=by unfold PW.magneticWeight;ring
    simp_rw [eq];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    have r1:(∑i:I j,(i.val:ℝ))=∑i ∈ Finset.range (j+1),(i:ℝ):=Fin.sum_univ_eq_sum_range _ _
    have r2:(∑i:I j,(i.val:ℝ)^2)=∑i ∈ Finset.range (j+1),(i:ℝ)^2:=Fin.sum_univ_eq_sum_range (fun k:ℕ=>(k:ℝ)^2) (j+1)
    rw [r1,r2,(sums (j+1)).1,(sums (j+1)).2]
    simp [I];ring
  rw [s,v,mul_zero];constructor
  · rfl
  · field_simp
theorem measured_variance (z:ℝ) (j:ℕ) (d:Point→Direction) (a:Point→ℝ) (a₀:a (Wilson.p₀ z)=1) (a₂:a (Wilson.p₂ z)=0) :
    (∫x,x ∂Born.measure wall d a (wave z j))=0 ∧ (∫x,x^2 ∂Born.measure wall d a (wave z j))=(j:ℝ)*(j+2)/12 := by
  rw [born_uniform _ _ _ _ a₀ a₂];exact magnetic_moments j
#print axioms born_uniform
#print axioms measured_variance
end LQG.Kinematics.Graph.PL.Surface.Probe
