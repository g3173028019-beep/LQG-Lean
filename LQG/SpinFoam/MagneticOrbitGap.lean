import LQG.SpinFoam.DimensionFreeCartan
import Mathlib.Topology.Order.Compact

/-! Angular interference distinguishes coincident maximal rays from genuine
stationary rays. On a nonzero Cartan boost, every pair except the two matched
axial polarizations admits a strict all-rapidity-chart exponential gap.
The two endpoint values of the compactified radial interval are essential. -/
namespace LQG.SpinFoam.Magnetic
open Real Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section

theorem coherent_diagonal_refined (n:ℕ)(a b c d:ℂ){t:ℝ}(ht:0 ≤ t):
    ‖diagonalPoly n a b c d t‖ ≤ ((√‖a*c‖+√(‖b*d‖*t))^2)^n:=by
  let A:=‖a*c‖;let B:=‖b*d‖
  let V(k:ℕ):ℝ:=(n.choose k:ℝ)*(√A)^(n-k)*(√(B*t))^k
  have A0:0 ≤ A:=norm_nonneg _
  have B0:0 ≤ B:=norm_nonneg _
  have h(k:ℕ):‖coeff n k a b*coeff n k c d*(t:ℂ)^k‖=(V k)^2:=by
    calc
      _ = (n.choose k:ℝ)^2 * A^(n-k) * (B*t)^k := by
        simp only [A,B,coeff,norm_mul,norm_pow,Complex.norm_natCast,norm_real,Real.norm_of_nonneg ht,mul_pow];ring
      _ = _ := by
        unfold V
        simp only [mul_pow];rw [pow_right_comm (√A) (n-k) 2,pow_right_comm (√(B*t)) k 2,Real.sq_sqrt A0, Real.sq_sqrt (mul_nonneg B0 ht),mul_pow]
  have sumV:(∑k ∈ range (n+1),V k)=(√A+√(B*t))^n:=by
    rw [add_comm (√A),add_pow (√(B*t)) (√A) n];apply sum_congr rfl;intro k _;unfold V;ring
  apply (norm_sum_le _ _).trans
  simp_rw [h]
  exact (sum_sq_le_sq_sum_of_nonneg (fun k _=>show 0 ≤ V k by unfold V;positivity)).trans_eq (by rw [sumV,pow_right_comm])

def orbitRatio (c A B u:ℝ):ℝ:=(√A*√(1-u)+√B*√u)^2/√(1+c*u*(1-u))

theorem compact_orbit_gap {c A B:ℝ}(hc:0 < c)(hA:0 ≤ A)(hB:0 ≤ B)(ht:A+B ≤ 1)(a:A < 1)(b:B < 1):
    ∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀u∈Icc (0:ℝ) 1,orbitRatio c A B u ≤ q :=by
  have pos(u:ℝ)(hu:u∈Icc (0:ℝ) 1):0 < 1+c*u*(1-u):=by have h0:=hu.1;have h1:=hu.2;positivity
  have M:ContinuousOn (orbitRatio c A B) (Icc 0 1):=by
    have CN:Continuous (fun u:ℝ=>(√A*√(1-u)+√B*√u)^2):=by fun_prop
    have CD:Continuous (fun u:ℝ=>√(1+c*u*(1-u))):=by fun_prop
    exact CN.continuousOn.div CD.continuousOn (fun u hu=>(sqrt_pos.mpr (pos _ hu)).ne')
  obtain ⟨u,hu,U⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) M
  refine ⟨orbitRatio c A B u,div_nonneg (sq_nonneg _) (sqrt_nonneg _),?_,U⟩
  by_cases h0:u=0
  · subst u;simpa [orbitRatio,Real.sq_sqrt hA] using a
  by_cases h1:u=1
  · subst u;simpa [orbitRatio,Real.sq_sqrt hB] using b
  have z:0 < u:=lt_of_le_of_ne hu.1 (Ne.symm h0)
  have o:0 < 1-u:=sub_pos.mpr (lt_of_le_of_ne hu.2 h1)
  have CS:(√A*√(1-u)+√B*√u)^2 ≤ 1:=by
    have det:=sq_nonneg (√A*√u-√B*√(1-u))
    have ringId:(√A*√(1-u)+√B*√u)^2+(√A*√u-√B*√(1-u))^2=((√A)^2+(√B)^2)*((√(1-u))^2+(√u)^2):=by ring
    rw [sq_sqrt hA,sq_sqrt hB,sq_sqrt z.le,sq_sqrt o.le] at ringId
    linarith
  have D:1 < √(1+c*u*(1-u)):=by apply (Real.lt_sqrt (by norm_num)).mpr;have P:=mul_pos (mul_pos hc z) o;nlinarith
  unfold orbitRatio;rw [div_lt_one (by linarith)];exact CS.trans_lt D

theorem quotient_form {c A B t:ℝ}(hc:0 ≤ c)(hA:0 ≤ A)(hB:0 ≤ B)(ht:0 ≤ t):
    (√A+√(B*t))^2/√(productSize c t)=orbitRatio c A B (t/(1+t)):=by
  have hp:0 < 1+t:=by linarith
  have hsq:0 < √(1+t):=sqrt_pos.mpr hp
  have u:1-t/(1+t)=1/(1+t):=by field_simp [hp.ne'] <;> ring
  have T:1+c*(t/(1+t))*(1/(1+t))=productSize c t/(1+t)^2:=by unfold productSize;field_simp [hp.ne'] <;> ring
  have nn:=productSize_pos hc ht
  rw [orbitRatio,u,T,sqrt_div (by positivity : (0:ℝ) ≤ 1),sqrt_div ht,sqrt_div nn.le,sqrt_sq hp.le,Real.sqrt_one,sqrt_mul hB]
  rw [show √A*(1/√(1+t))+√B*(√t/√(1+t))=(√A+√B*√t)/√(1+t) by ring,div_pow,sq_sqrt hp.le]
  field_simp [hsq.ne',(sqrt_pos.mpr nn).ne',hp.ne']

#print axioms coherent_diagonal_refined
#print axioms compact_orbit_gap
#print axioms quotient_form
end
end LQG.SpinFoam.Magnetic
