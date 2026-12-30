import LQG.Phenomenology.SolvableClockThresholdOrders
import LQG.Phenomenology.QuantumDensityVolumeInterference

/-! # Clock amplitudes for two preparations with identical measured volumes
The actual folded eigenfunction row at n=2 is not fitted or postulated.
The two opposite real preparations use the same physical kets, and undo
or reinforce the constant term of that row. -/
namespace LQG.Phenomenology.ClockReturn
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
noncomputable section

def ratio:ℝ:=Real.sqrt 2/Real.sqrt 17
def second:ℝ:=3/Real.sqrt 17
def prep (σ:ℝ):Hilb:=((2*ratio:ℝ):ℂ) • eye 0+((σ*second:ℝ):ℂ) • eye 1
def pairRow (σ k:ℝ):ℂ:=(2*ratio:ℝ)*folded 1 1 k+(σ*second:ℝ)*folded 1 2 k
def pairAmp (σ s:ℝ):ℂ:=∫k in Ioi (0:ℝ),pairRow σ k*Complex.exp (I*(s:ℂ)*k)

theorem weight_squares:ratio^2=2/17 ∧ second^2=9/17:=by
  constructor <;> norm_num [ratio,second,div_pow,Real.sq_sqrt]

theorem initial_volume_law {σ:ℝ}(hs:σ^2=1)(j:ℕ):
    ‖prep σ j‖^2=if j=0 then 8/17 else if j=1 then 9/17 else 0:=by
  change ‖((2*ratio:ℝ):ℂ)*eye 0 j+((σ*second:ℝ):ℂ)*eye 1 j‖^2=_
  rw [sample_eye,sample_eye]
  by_cases h0:j=0
  · subst j;simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,weight_squares.1];norm_num
  · by_cases h1:j=1
    · subst j;simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,weight_squares.2,hs]
    · simp [h0,h1]

theorem prepared_unit {σ:ℝ}(hs:σ^2=1):‖prep σ‖=1:=by
  have he:inner ℂ (prep σ) (prep σ)=1:=by
    simp only [prep,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,eye_test,Complex.conj_ofReal,sample_eye]
    norm_num only [if_pos,if_neg,Nat.zero_ne_one,one_ne_zero,mul_zero,mul_one,zero_add,add_zero]
    have w: (2*ratio)*(2*ratio)+(σ*second)*(σ*second)=1:=by
      calc _=4*ratio^2+σ^2*second^2:=by ring
           _=_:=by rw [weight_squares.1,weight_squares.2,hs];norm_num
    exact_mod_cast w
  have hw:‖prep σ‖^2=1:=by rw [←inner_self_eq_norm_sq (𝕜:=ℂ)];exact congrArg Complex.re he
  nlinarith only [hw,norm_nonneg (prep σ)]

theorem cross_weight {k:ℝ}(hk:0<k):folded 1 2 k=((Real.sqrt 2:ℂ)*(2-(k:ℂ)^2)/3)*(firstWeight k:ℂ):=by
  rw [←first_weight hk];unfold folded;rw [neighbor_row];ring

theorem pair_row_factor {k:ℝ}(hk:0<k)(σ:ℝ):
    pairRow σ k=(ratio:ℂ)*(2*(1+(σ:ℂ))-(σ:ℂ)*(k:ℂ)^2)*(firstWeight k:ℂ):=by
  rw [pairRow,first_weight hk,cross_weight hk];unfold ratio second;push_cast;ring

theorem clock_moment_zero (s:ℝ):momentAmp 0 s=clockAmp s:=by
  rw [clock_integral];unfold momentAmp;simp [inserted]

theorem measured_pair_amplitude (σ s:ℝ):pairAmp σ s=
    (ratio:ℂ)*(2*(1+(σ:ℂ))*clockAmp s-(σ:ℂ)*momentAmp 2 s):=by
  unfold pairAmp
  rw [←clock_moment_zero];unfold momentAmp
  rw [←integral_const_mul,←integral_const_mul,←integral_sub ((inserted_integrable 0 s).const_mul _) ((inserted_integrable 2 s).const_mul _),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
  dsimp only;rw [pair_row_factor hk];unfold inserted;ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.initial_volume_law
#print axioms LQG.Phenomenology.ClockReturn.prepared_unit
#print axioms LQG.Phenomenology.ClockReturn.measured_pair_amplitude
