import LQG.SpinFoam.MagneticWeylReflection

/-! Reversing the Lorentzian boost reverses the phase while leaving every
magnetic modulus invariant; no choice of positive Cartan rapidity is needed. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set Finset
open scoped ComplexConjugate
noncomputable section

theorem opposite_boost (γ r:ℝ)(n k:ℕ):
    magneticTransfer γ (-r) n k=conj (magneticTransfer γ r n k):=by
  have Eq(t:ℝ):magIntegrand γ (-r) n k t=conj (magIntegrand γ r n k t):=by
    have e:separation (-r)=separation r:=by simp [separation]
    have L:Real.log (length (-r) t/length r t)= -Real.log (length r t/length (-r) t):=by
      rw [←inv_div,Real.log_inv]
    simp only [magIntegrand,weight,neg_neg,e,L,map_mul,map_div₀,map_pow,conj_ofReal,map_natCast,
      ←exp_conj,conj_I]
    congr 3;push_cast;ring
  simp only [magneticTransfer,map_mul,map_add,map_natCast,map_one,←integral_conj]
  simp_rw [Eq]

def magneticMass (γ R:ℝ)(n:ℕ):ℝ:=∑k∈range (n+1),‖magneticTransfer γ (R/2) n k‖^2

theorem mass_even (γ R:ℝ)(n:ℕ):magneticMass γ (-R) n=magneticMass γ R n:=by
  simp [magneticMass,neg_div,opposite_boost]

theorem mass_abs (γ R:ℝ)(n:ℕ):magneticMass γ |R| n=magneticMass γ R n:=by
  rcases le_total 0 R with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mass_even]
#print axioms opposite_boost
#print axioms mass_abs
end
end LQG.SpinFoam.Magnetic
