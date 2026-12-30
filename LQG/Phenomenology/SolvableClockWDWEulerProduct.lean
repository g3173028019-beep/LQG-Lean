import LQG.Phenomenology.SolvableClockWDWEulerPhase
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The Euler phase belongs to the actual gamma reflection coefficient
Passing to the limit in finite Euler products fixes the continuous lift.
No principal-argument differentiation or implicit (2π) choice is used. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Filter Finset Complex
open scoped Topology ComplexConjugate
noncomputable section

def phaseUnit(x:ℝ):ℂ:=Complex.exp (2*(x:ℂ)*I)
def phaseCut(k:ℝ)(n:ℕ):ℝ:=(∑j∈range (n+1),Real.arctan (k/((j:ℝ)+1)))-k*Real.log n

private theorem unit_add(x y:ℝ):phaseUnit (x+y)=phaseUnit x*phaseUnit y:=by
  unfold phaseUnit; rw [←Complex.exp_add];push_cast;ring_nf
private theorem sum_units (x:ℕ→ℝ)(n:ℕ):
    ∏j∈range n,phaseUnit (x j)=phaseUnit (∑j∈range n,x j):=by
  induction n with
  | zero=>simp [phaseUnit]
  | succ n ih=>rw [sum_range_succ,prod_range_succ,ih,unit_add]

private theorem half_angle (x:ℝ):Complex.exp (((Real.arctan x:ℝ):ℂ)*I)=
    (1+(x:ℂ)*I)/(Real.sqrt (1+x^2):ℂ):=by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_arctan,Real.sin_arctan]
  push_cast;ring

private theorem product_cell {a:ℝ}(ha:0<a)(k:ℝ):
    ((a:ℂ)+I*k)/((a:ℂ)-I*k)=phaseUnit (Real.arctan (k/a)):=by
  let x:=k/a;let y:=(Real.arctan x:ℂ)*I
  have e:phaseUnit (Real.arctan x)=Complex.exp y/Complex.exp (-y):=by
    rw [←Complex.exp_sub];unfold phaseUnit y;congr 1;ring
  have h:Complex.exp (-y)=(1-(x:ℂ)*I)/(Real.sqrt (1+x^2):ℂ):=by
    simpa [y,Real.arctan_neg,neg_mul,neg_sq,sub_eq_add_neg] using (half_angle (-x))
  rw [show Real.arctan (k/a)=Real.arctan x by rfl,e,h,show Complex.exp y=_ from half_angle x]
  rw [div_div_div_comm,div_self (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),div_one]
  have a0:(a:ℂ)≠0:=ofReal_ne_zero.mpr ha.ne'
  have d:(a:ℂ)-I*k≠0:=by intro H;have t:=congrArg Complex.re H;simp [Complex.mul_re] at t;linarith
  have e0:1-(x:ℂ)*I≠0:=by intro H;have t:=congrArg Complex.re H;simp [Complex.mul_re] at t
  apply (div_eq_div_iff d e0).2
  unfold x;push_cast;field_simp [a0]

theorem finite_gamma_phase (k:ℝ){n:ℕ}(hn:0<n):
    GammaSeq (1-I*k) n/GammaSeq (1+I*k) n=phaseUnit (phaseCut k n):=by
  have B:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have fact:(n.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero n)
  let X:=1-I*(k:ℂ);let Y:=1+I*(k:ℂ)
  have power:((n:ℂ)^X)/((n:ℂ)^Y)=phaseUnit (-k*Real.log n):=by
    rw [←Complex.cpow_sub _ _ B,Complex.cpow_def_of_ne_zero B]
    have z:Complex.log (n:ℂ)=(Real.log n:ℂ):=by simpa using (Complex.ofReal_log (Nat.cast_nonneg n:0≤(n:ℝ))).symm
    rw [z];unfold phaseUnit X Y;push_cast;congr 1;ring
  change GammaSeq X n/GammaSeq Y n=_
  unfold GammaSeq
  rw [div_div_div_comm,mul_div_mul_right _ _ fact,div_div_eq_mul_div,power]
  rw [mul_div_assoc,←Finset.prod_div_distrib]
  have u:∏ j∈range (n+1),(Y+(j:ℂ))/(X+(j:ℂ))=
      ∏ j∈range (n+1),phaseUnit (Real.arctan (k/((j:ℝ)+1))):=by
    apply prod_congr rfl;intro j _
    convert product_cell (a:=(j:ℝ)+1) (by positivity) k using 2 <;> dsimp [X,Y] <;> push_cast <;> ring
  rw [u,sum_units,←unit_add];unfold phaseCut;congr 1;ring

theorem phaseCut_limit(k:ℝ):Tendsto (phaseCut k) atTop (𝓝 (phase k)):=by
  have p:Tendsto (fun n:ℕ=>(harmonic (n+1):ℝ)-Real.log n) atTop (𝓝 Real.eulerMascheroniConstant):=by
    have H:=Real.tendsto_harmonic_sub_log.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    rw [add_zero] at H
    apply H.congr;intro n;rw [harmonic_succ];push_cast;ring
  have h:=((tendsto_add_atTop_iff_nat 1).2 (lag_summable k).hasSum.tendsto_sum_nat).add (p.const_mul k)
  unfold phase;rw [mul_comm Real.eulerMascheroniConstant k,add_comm]
  apply h.congr;intro n
  change (∑j∈range (n+1),lag j k)+k*((harmonic (n+1):ℝ)-Real.log n)=_
  unfold phaseCut harmonic
  push_cast
  change (∑j∈range (n+1),(Real.arctan (k/((j:ℝ)+1))-k/((j:ℝ)+1)))+_=_
  rw [sum_sub_distrib];simp_rw [div_eq_mul_inv];rw [←mul_sum];ring

theorem gamma_phase_lift(k:ℝ):
    Gamma (1-I*k)/Gamma (1+I*k)=phaseUnit (phase k):=by
  have H:= (GammaSeq_tendsto_Gamma (1-I*k)).div (GammaSeq_tendsto_Gamma (1+I*k))
    (Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re]))
  have C:Continuous phaseUnit:=by unfold phaseUnit;fun_prop
  have T: Tendsto (fun n=>phaseUnit (phaseCut k n)) atTop (𝓝 (phaseUnit (phase k))):=C.continuousAt.tendsto.comp (phaseCut_limit k)
  exact tendsto_nhds_unique (H.congr' ((eventually_gt_atTop 0).mono fun n hn=>finite_gamma_phase k hn)) T

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.gamma_phase_lift
