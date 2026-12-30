import LQG.Phenomenology.ThiemannVolumeActualWall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Full-spectrum volume detectors: the actual GR-chart Jacobian
d b/dt and its first derivative have integrable exponential envelopes,
uniform over the full outgoing coordinate t≥0. This is what makes a
single physical volume label an honest spectral test. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def outerDen (M:Model)(t:ℝ):ℝ:=1+(M.γ*cosh t)^2
def outerJac (M:Model)(t:ℝ):ℝ:=M.γ*sinh t/outerDen M t
def outerJacD (M:Model)(t:ℝ):ℝ:=(M.γ*cosh t)/outerDen M t-
    2*(M.γ*sinh t)^2*(M.γ*cosh t)/(outerDen M t)^2
def outerTest(M:Model)(N t:ℝ):ℝ:=outerJac M t*cos (2*N*physicalB M true t)
def outerTestD(M:Model)(N t:ℝ):ℝ:=outerJacD M t*cos (2*N*physicalB M true t)-
    (2*N)*(outerJac M t)^2*sin (2*N*physicalB M true t)

theorem den_pos(M:Model)(t:ℝ):0<outerDen M t:=by unfold outerDen;positivity
theorem outerB_D (M:Model)(t:ℝ):HasDerivAt (physicalB M true) (outerJac M t) t:=by
  have d:HasDerivAt (fun y:ℝ=>M.γ*cosh y) (M.γ*sinh t) t:=(hasDerivAt_cosh t).const_mul _
  convert ((Real.hasDerivAt_arctan _).comp t d).const_add (π/2) using 1 <;> first | rfl | (dsimp [physicalB,outerJac,outerDen,Function.comp_def];ring)
theorem outerJac_D (M:Model)(t:ℝ):HasDerivAt (outerJac M) (outerJacD M t) t:=by
  have C:HasDerivAt (fun y:ℝ=>M.γ*cosh y) (M.γ*sinh t) t:=(hasDerivAt_cosh t).const_mul _
  have S:HasDerivAt (fun y:ℝ=>M.γ*sinh y) (M.γ*cosh t) t:=(hasDerivAt_sinh t).const_mul _
  have D:=((C.pow 2).const_add 1)
  convert S.div D (den_pos M t).ne' using 1
  · rfl
  · simp only [Pi.pow_apply,outerJacD,outerDen,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [show (1+(M.γ*cosh t)^2)≠0 by positivity] <;> ring
theorem outerTest_D (M:Model)(N t:ℝ):HasDerivAt (outerTest M N) (outerTestD M N t) t:=by
  convert (outerJac_D M t).mul (((outerB_D M t).const_mul (2*N)).cos) using 1
  all_goals first | rfl | (dsimp [outerTest,outerTestD,Function.comp_def];ring) | ring

theorem jac_envelopes (M:Model){t:ℝ}(ht:0≤t):
    |outerJac M t|≤(2/M.γ)*exp (-t) ∧ |outerJacD M t|≤(6/M.γ)*exp (-t):=by
  let A:=M.γ*cosh t;let B:=M.γ*sinh t;let D:=outerDen M t
  have p:0<A:=mul_pos M.γ_pos (cosh_pos _)
  have b:0≤B:=mul_nonneg M.γ_pos.le (sinh_nonneg_iff.mpr ht)
  have d:0<D:=den_pos M t
  have h:B≤A:=mul_le_mul_of_nonneg_left (sinh_lt_cosh t).le M.γ_pos.le
  have q:A^2≤D:=by dsimp [A,D,outerDen];linarith
  have d1:A/D≤1/A:=by rw [div_le_div_iff₀ d p];nlinarith only [q]
  have e:1/A≤(2/M.γ)*exp (-t):=by
    rw [exp_neg,←div_eq_mul_inv,div_div,div_le_div_iff₀ p (mul_pos M.γ_pos (exp_pos _))]
    have v:exp t≤2*cosh t:=by rw [Real.cosh_eq];linarith [exp_pos (-t)]
    dsimp [A];nlinarith only [mul_le_mul_of_nonneg_left v M.γ_pos.le]
  constructor
  · change |B/D|≤_;rw [abs_of_nonneg (div_nonneg b d.le)]
    exact (div_le_div_of_nonneg_right h d.le).trans (d1.trans e)
  · change |A/D-2*B^2*A/D^2|≤_
    have v:B^2≤D:=(pow_le_pow_left₀ b h 2).trans q
    have l:2*B^2*A/D^2≤2*(A/D):=by
      rw [show 2*(A/D)=2*A/D by ring,div_le_div_iff₀ (sq_pos_of_pos d) d]
      nlinarith only [mul_le_mul_of_nonneg_right v (show 0≤2*A*D by positivity)]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (div_nonneg p.le d.le),abs_of_nonneg (by positivity)]
    rw [show 6/M.γ*exp (-t)=3*(2/M.γ*exp (-t)) by ring];linarith only [l,d1,e]

theorem test_envelopes (M:Model)(N:ℝ){t:ℝ}(ht:0≤t):
    |outerTest M N t|≤(2/M.γ)*exp (-t) ∧
    |outerTestD M N t|≤(6/M.γ+8*|N|/M.γ^2)*exp (-t):=by
  obtain ⟨J,D⟩:=jac_envelopes M ht
  have P:0≤2/M.γ:=by positivity [M.γ_pos]
  have E:0≤exp (-t):=(exp_pos _).le
  have e:exp (-t)≤1:=by rw [Real.exp_le_one_iff];linarith
  have s:|outerJac M t|^2≤(2/M.γ)^2*exp (-t):=by
    have l:=pow_le_pow_left₀ (abs_nonneg _) J 2
    rw [mul_pow] at l
    exact l.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg E (sub_nonneg.mpr e)]) (sq_nonneg _))
  constructor
  · unfold outerTest;rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans J
  · unfold outerTestD;apply (abs_sub _ _).trans;simp only [abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have a : |outerJacD M t| *|cos (2*N*physicalB M true t)|≤(6/M.γ)*exp (-t):=(mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans D
    have z:=mul_le_of_le_one_right (show 0≤2*|N| *|outerJac M t|^2 by positivity) (abs_sin_le_one (2*N*physicalB M true t))
    have k:=mul_le_mul_of_nonneg_left s (show 0≤2*|N| by positivity)
    have A:2*|N| *((2/M.γ)^2*exp (-t))=(8*|N|/M.γ^2)*exp (-t):=by ring
    linarith

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.test_envelopes
