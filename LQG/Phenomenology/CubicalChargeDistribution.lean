import LQG.Phenomenology.CubicalGaussianLimit
import LQG.Phenomenology.CubicalChargeLaw
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Weak limit of the finite one-axis Gauss charge readout
The fixed-axis charge obtained from the Fourier weights of the exact
vertex orbit is a finite probability measure. Scaling all coherent
spins by m makes the charge divided by √m converge in distribution
to the centered real Gaussian with the computed axis variance. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.SpinFoam
open LQG.SpinFoam.Edge (ray)
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal
noncomputable section
variable {E:Type*} [Fintype E] [DecidableEq E]

def stepPMF (n:E→ℕ) (F:E→SU2) (k:Fin 3):PMF (Steps n):=
  PMF.ofFintype (fun ω=>ENNReal.ofReal (chargeProb F k ω)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun ω _=>chargeProb_nonneg F k ω),chargeProb_sum,ENNReal.ofReal_one])

def chargeObservable {n:E→ℕ} (m:ℕ) (ω:Steps n):ℝ:=(chargeOf ω:ℝ)/sqrt (m:ℝ)

def scaledLaw (n:E→ℕ) (F:E→SU2) (k:Fin 3) (m:ℕ):ProbabilityMeasure ℝ:=
  ⟨((stepPMF (fun e=>m*n e) F k).map (chargeObservable m)).toMeasure,inferInstance⟩

theorem normalized_law (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
    normalizedReturn n F k t=∑ω:Steps n,(chargeProb F k ω:ℂ)*fourierWave t (chargeOf ω):=by
  rw [normalizedReturn,charge_law_on_graph,mul_div_cancel_left₀]
  exact_mod_cast (haarMass_pos n).ne'

theorem actual_char (n:E→ℕ) (F:E→SU2) (k:Fin 3) (m:ℕ) (t:ℝ):
    charFun (scaledLaw n F k m:Measure ℝ) t =
      normalizedReturn (fun e=>m*n e) F k (scaledAngle t m):=by
  let N:E→ℕ:=fun e=>m*n e
  letI : MeasurableSpace (Steps N):=⊤
  letI : MeasurableSingletonClass (Steps N):=⟨fun _=>trivial⟩
  have hmeas:Measurable (@chargeObservable E _ N m):=fun _ _=>trivial
  change charFun (((stepPMF N F k).map (chargeObservable m)).toMeasure) t=_
  rw [←PMF.toMeasure_map (chargeObservable m) (stepPMF N F k) hmeas,charFun_apply_real,integral_map hmeas.aemeasurable (by fun_prop),
    PMF.integral_eq_sum,normalized_law]
  apply Finset.sum_congr rfl;intro ω _
  change (ENNReal.ofReal (chargeProb F k ω)).toReal • Complex.exp (_*_*Complex.I)=_
  rw [ENNReal.toReal_ofReal (chargeProb_nonneg ..),Complex.real_smul]
  congr 1;unfold fourierWave scaledAngle chargeObservable;push_cast;congr 1;ring

def axisVar (n:E→ℕ) (F:E→SU2) (k:Fin 3):ℝ≥0:=⟨meanSquare n F k, by
    apply div_nonneg (Finset.sum_nonneg (fun e _=>mul_nonneg (by positivity) (sub_nonneg.mpr (transverse_population (F e) k)))) (by norm_num)⟩

theorem gaussian_charge_law (n:E→ℕ) (F:E→SU2) (k:Fin 3):
    Tendsto (scaledLaw n F k) atTop (𝓝 (⟨gaussianReal 0 (axisVar n F k),inferInstance⟩:ProbabilityMeasure ℝ)):=by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr;intro t
  simp_rw [actual_char];rw [ProbabilityMeasure.coe_mk,charFun_gaussianReal]
  convert central_return n F k t using 2
  rw [Complex.ofReal_exp];congr 1;push_cast;change _= -(t:ℂ)^2*(meanSquare n F k:ℂ)/2
  change (t:ℂ)*0*Complex.I-(meanSquare n F k:ℂ)*(t:ℂ)^2/2= _;ring

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.gaussian_charge_law
