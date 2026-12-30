import LQG.Kinematics.MagneticBornLaw
/-! The measurable law of a difference of two independently uniform
magnetic slots. Keeping both labels before pushing them to the real line
retains degeneracies, including the double zero for two half spins. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Spin
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
def pairLaw (j:ℕ) (a b:ℝ):Measure ℝ :=
  Measure.sum (fun p:I j × I j=>(↑(((j+1:ℝ≥0)⁻¹)^2):ℝ≥0∞) • Measure.dirac (a*PW.magneticWeight j p.1-b*PW.magneticWeight j p.2))
instance pairFinite (j:ℕ) (a b:ℝ):IsFiniteMeasure (pairLaw j a b):=by
  constructor;rw [pairLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _=>ENNReal.coe_lt_top)
theorem pair_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (j:ℕ) (a b:ℝ) (f:ℝ→E) : (∫x,f x ∂pairLaw j a b)=((j+1:ℝ)⁻¹)^2 •
      ∑ k:I j,∑ l:I j,f (a*PW.magneticWeight j k-b*PW.magneticWeight j l) := by
  rw [pairLaw,integral_sum_dirac (fun _=>ENNReal.coe_ne_top),tsum_fintype,Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  simp only [NNReal.coe_pow,ENNReal.coe_toReal,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
theorem pair_char (j:ℕ) (a b t:ℝ) :
    charFun (pairLaw j a b) t=
      charFun (uniform j) (a*t)*charFun (uniform j) (-(b*t)) := by
  have eq:charFun (pairLaw j a b) t=∫r,Flux.oscillator r t ∂pairLaw j a b:=by
    rw [charFun_apply_real];congr 1;funext r;unfold Flux.oscillator;congr 1;ring
  have split (x y:ℝ):Flux.oscillator (a*x-b*y) t=Flux.oscillator x (a*t)*Flux.oscillator y (-(b*t)):=by
    unfold Flux.oscillator;rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [eq,pair_integral,char_uniform,char_uniform]
  simp only [split,←Finset.mul_sum,←Finset.sum_mul,Complex.real_smul]
  push_cast;ring

/-- Two independent magnetic half spins give difference ±1 with weight 1/4
each and zero with weight 1/2; the zero outcome is not a spin-zero input. -/
theorem half_spin_probabilities : pairLaw 1 1 1 {(-1:ℝ)}=1/4 ∧ pairLaw 1 1 1 {(0:ℝ)}=1/2 ∧ pairLaw 1 1 1 {(1:ℝ)}=1/4:=by
  have atom_value (t:ℝ):pairLaw 1 1 1 {t}=
      ∑i:Fin 2,∑k:Fin 2,(↑(((1+1:ℝ≥0)⁻¹)^2):ℝ≥0∞)*(if PW.magneticWeight 1 i-PW.magneticWeight 1 k=t then 1 else 0):=by
    rw [pairLaw,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro k _
    simp only [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,smul_eq_mul,one_mul,Nat.cast_one]
  rw [atom_value,atom_value,atom_value];norm_num [Fin.sum_univ_two,PW.magneticWeight,ENNReal.coe_pow,ENNReal.coe_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]
#print axioms pair_char
#print axioms half_spin_probabilities
end LQG.Kinematics.Graph.PL.Surface.Probe
