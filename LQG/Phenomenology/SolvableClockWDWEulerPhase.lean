import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Differentiating the Euler phases without choosing a discontinuous argument
The continuous lift of the scattering phase is built from the summable
residual arctan(k/m)−k/m. Differentiation twice is local-uniform on arbitrary
bounded k-intervals, not a differentiation of an asymptotic expansion. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Real Set Filter
open scoped Topology
noncomputable section
private def m(i:ℕ):ℝ:=(i:ℝ)+1
private theorem mp(i:ℕ):0<m i:=by unfold m;positivity
private theorem large(i:ℕ):1≤m i:=by unfold m;linarith [Nat.cast_nonneg (α:=ℝ) i]

def lag(i:ℕ)(k:ℝ):ℝ:=Real.arctan (k/m i)-k/m i
def delay(i:ℕ)(k:ℝ):ℝ:= -(k^2)/(m i*((m i)^2+k^2))
def chirp(i:ℕ)(k:ℝ):ℝ:= -(2*m i*k)/((m i)^2+k^2)^2
def phase(k:ℝ):ℝ:=eulerMascheroniConstant*k+∑'i:ℕ,lag i k
def delayPhase(k:ℝ):ℝ:=eulerMascheroniConstant+∑'i:ℕ,delay i k
def chirpPhase(k:ℝ):ℝ:=∑'i:ℕ,chirp i k

theorem lag_deriv(i:ℕ)(k:ℝ):HasDerivAt (lag i) (delay i k) k:=by
  have d:HasDerivAt (fun x:ℝ=>x/m i) (1/m i) k:=(hasDerivAt_id k).div_const _
  apply (d.arctan.sub d).congr_deriv;unfold delay
  field_simp [(mp i).ne',show (m i)^2+k^2≠0 by positivity [mp i]];ring

theorem delay_deriv(i:ℕ)(k:ℝ):HasDerivAt (delay i) (chirp i k) k:=by
  have d:HasDerivAt (fun x:ℝ=>x^2) (2*k) k:=by simpa using hasDerivAt_pow 2 k
  have hp:0<(m i)^2+k^2:=by positivity [mp i]
  apply (d.neg.div ((d.const_add ((m i)^2)).const_mul (m i)) (mul_pos (mp i) hp).ne').congr_deriv
  unfold chirp;simp only [Pi.neg_apply];field_simp [(mp i).ne',hp.ne'];ring

private theorem invSquare:Summable (fun i:ℕ=>1/(m i)^2):=by
  have h:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [m,Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h)

theorem delay_bd {R k:ℝ}(h:|k|≤R)(i:ℕ):‖delay i k‖≤R^2*(1/(m i)^2):=by
  have b:=mp i;have hR:0≤R:=(abs_nonneg _).trans h;have e:0<(m i)^2+k^2:=by positivity
  rw [delay,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (mul_pos b e)]
  have m2:1≤m i:=large i
  calc _≤R^2/((m i)^2):=div_le_div₀ (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2) (sq_pos_of_pos b) (by nlinarith only [mul_le_mul_of_nonneg_right m2 e.le,sq_nonneg k])
       _=_:=by ring

theorem chirp_bd {R k:ℝ}(h:|k|≤R)(i:ℕ):‖chirp i k‖≤(2*R)*(1/(m i)^2):=by
  have b:=mp i;have hR:0≤R:=(abs_nonneg _).trans h;have e:0<(m i)^2+k^2:=by positivity
  rw [chirp,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity:0<2*m i),abs_of_nonneg (sq_nonneg ((m i)^2+k^2))]
  calc _≤2*m i*R/((m i)^2)^2:=div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg k]) 2)
       _=(2*R*(1/(m i)^2))/m i:=by field_simp [b.ne']
       _≤_:=div_le_self (by positivity) (large i)

theorem lag_summable (k:ℝ):Summable (fun i:ℕ=>lag i k):=by
  let R:=|k|+1
  have p:0<R:=by dsimp [R];positivity
  refine summable_of_summable_hasDerivAt_of_isPreconnected (invSquare.mul_left (R^2)) isOpen_Ioo isPreconnected_Ioo
    (fun i x _=>lag_deriv i x) (fun i x (h:x∈Ioo (-R) R)=>delay_bd (abs_le.mpr ⟨h.1.le,h.2.le⟩) i) (show 0∈Ioo (-R) R by constructor <;> linarith) (by simp [lag]) ?_
  exact ⟨by dsimp [R];linarith [neg_abs_le k],by dsimp [R];linarith [le_abs_self k]⟩

theorem phase_deriv(k:ℝ):HasDerivAt phase (delayPhase k) k:=by
  let R:=|k|+1;have p:0<R:=by dsimp [R];positivity
  have hK:k∈Ioo (-R) R:=⟨by dsimp [R];linarith [neg_abs_le k],by dsimp [R];linarith [le_abs_self k]⟩
  have h:=hasDerivAt_tsum_of_isPreconnected (invSquare.mul_left (R^2)) isOpen_Ioo isPreconnected_Ioo
    (fun i x _=>lag_deriv i x) (fun i x (h:x∈Ioo (-R) R)=>delay_bd (abs_le.mpr ⟨h.1.le,h.2.le⟩) i) (show 0∈Ioo (-R) R by constructor <;> linarith) (lag_summable 0) hK
  change HasDerivAt ((fun y:ℝ=>eulerMascheroniConstant*y)+(fun y=>∑'i:ℕ,lag i y)) (eulerMascheroniConstant+∑'i:ℕ,delay i k) k
  simpa only [id_eq,mul_one] using ((hasDerivAt_id k).const_mul eulerMascheroniConstant).add h

theorem delayPhase_deriv(k:ℝ):HasDerivAt delayPhase (chirpPhase k) k:=by
  let R:=|k|+1;have p:0<R:=by dsimp [R];positivity
  have hK:k∈Ioo (-R) R:=⟨by dsimp [R];linarith [neg_abs_le k],by dsimp [R];linarith [le_abs_self k]⟩
  have h:=hasDerivAt_tsum_of_isPreconnected (invSquare.mul_left (2*R)) isOpen_Ioo isPreconnected_Ioo
    (fun i x _=>delay_deriv i x) (fun i x (h:x∈Ioo (-R) R)=>chirp_bd (abs_le.mpr ⟨h.1.le,h.2.le⟩) i) (show 0∈Ioo (-R) R by constructor <;> linarith) (by simp [delay]) hK
  exact h.const_add _

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.phase_deriv
#print axioms LQG.Phenomenology.ClockReturn.WDW.delayPhase_deriv
