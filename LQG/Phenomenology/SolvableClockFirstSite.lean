import LQG.Phenomenology.SolvableSmallVolumeProbability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Spectral input for the return of a real minimal-volume state
Craig arXiv:1207.5601v3 Eqs. (3.11a),(3.14c),(3.16) in the PDF:
explicit physical eigenvectors and their even-k, even-volume resolution.
The normalized state of |ν|=4λ is (|+4λ⟩+|−4λ⟩)/√2. Folding k to
k>0 and combining both volume orientations are two different factors of
two in its probability. No full LQG propagator is stipulated here. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set Finset MeasureTheory
open scoped Topology BigOperators Interval ComplexConjugate
noncomputable section

def spectralPolynomial (k:ℝ)(n:ℕ):ℂ:=
  (I*k)*∑m∈range (2*n+1),(∏l∈range (2*n-1),(I*k+(m:ℂ)-((l:ℂ)+1)))/((m.factorial:ℂ)*((2*n-m).factorial:ℂ))

theorem first_polynomial (k:ℝ):spectralPolynomial k 1= -2*(k:ℂ)^2:=by
  norm_num [spectralPolynomial,sum_range_succ,prod_range_succ,Nat.factorial];ring_nf;simp [Complex.I_sq]

theorem second_polynomial (k:ℝ):spectralPolynomial k 2=2*(k:ℂ)^2*((k:ℂ)^2-2)/3:=by
  norm_num [spectralPolynomial,sum_range_succ,prod_range_succ,Nat.factorial];ring_nf;simp [Complex.I_sq,show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num];ring

def evenBra (n:ℕ)(k:ℝ):ℂ:=(Real.sqrt ((n:ℝ)/(2*|k*Real.sinh (π*k)|)):ℂ)*spectralPolynomial k n
def folded (n m:ℕ)(k:ℝ):ℂ:=4*conj (evenBra n k)*evenBra m k
def firstWeight (k:ℝ):ℝ:=8*k^3/Real.sinh (π*k)

theorem first_weight {k:ℝ}(hk:0<k):folded 1 1 k=(firstWeight k:ℂ):=by
  have hs:0<Real.sinh (π*k):=Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)
  have hp:0<k*Real.sinh (π*k):=mul_pos hk hs
  let a:=Real.sqrt (1/(2*(k*Real.sinh (π*k))))
  have ha:a^2=1/(2*(k*Real.sinh (π*k))):=Real.sq_sqrt (by positivity)
  unfold folded evenBra;rw [first_polynomial,abs_of_pos hp];norm_num only [Nat.cast_one]
  change 4*conj ((a:ℂ)*(-2*(k:ℂ)^2))*((a:ℂ)*(-2*(k:ℂ)^2))=_
  simp only [map_mul,map_pow,map_neg,map_ofNat,Complex.conj_ofReal]
  have he:(a:ℂ)^2=(↑(1/(2*(k*Real.sinh (π*k))):ℝ):ℂ):=by rw [←Complex.ofReal_pow,ha]
  calc _=16*(a:ℂ)^2*(k:ℂ)^4:=by ring
       _=_:=by rw [he];unfold firstWeight;push_cast;field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne',show (Real.sinh (π*k):ℂ)≠0 by exact_mod_cast hs.ne'];ring

theorem neighbor_row (k:ℝ):evenBra 2 k=(Real.sqrt 2:ℂ)*(2-(k:ℂ)^2)/3*evenBra 1 k:=by
  unfold evenBra;rw [first_polynomial,second_polynomial];norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [show (2:ℝ)/(2*|k*Real.sinh (π*k)|)=2*(1/(2*|k*Real.sinh (π*k)|)) by ring,Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),Complex.ofReal_mul];ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.first_weight
#print axioms LQG.Phenomenology.ClockReturn.neighbor_row
