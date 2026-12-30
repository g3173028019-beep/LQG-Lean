import LQG.Canonical.VarTetra

/-! Sum of the four geometrically different conical child tangents and
the independent checks that every pair is acute and distinct at small
positive regulator. The mean tends to the parent's *one selected edge*,
not the average over all original tangents (which is zero here). -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Matrix Finset LQG.Geometry.FluxTetrahedron

def multiplier (ε:ℝ):ℝ:=1+3/coneScale ε
theorem child_sum (ε:ℝ) (i:E) (a:Fin 3):
   ∑j,child ε i j a=multiplier ε*edge i a:=by
  let A:ℝ:=(1+ε^2/3)/coneScale ε
  let B:ℝ:=ε^2/coneScale ε
  have e (j:E): child ε i j a=A*edge i a+B*edge j a+
      (if j=i then (1-A-B)*edge i a else 0):=by
    by_cases h:j=i
    · subst j;simp [child_formula];ring
    · simp [child_formula,h,Ne.symm h,A,B,div_eq_mul_inv];ring
  have bb:(∑ j:E,B*edge j a)=0:=by rw [←Finset.mul_sum,zero_sum,mul_zero]
  simp_rw [e];rw [sum_add_distrib,sum_add_distrib,bb]
  simp [multiplier,A,B,div_eq_mul_inv];ring

private theorem prod_axis (ε:ℝ) (i j:E) (h:i≠j):
  child ε i i ⬝ᵥ child ε i j=(coneScale ε)⁻¹ :=by
  simp [child_formula,h,dotProduct_smul,dotProduct_add,inner]

private theorem prod_arms (ε:ℝ) (i j k:E) (p:i≠j) (q:i≠k) (h:j≠k):
    child ε i j ⬝ᵥ child ε i k =
    (1-(4/9:ℝ)*ε^4)/(coneScale ε)^2 :=by
  simp [child_formula,p,q,h,Ne.symm p,Ne.symm q,Ne.symm h,dotProduct_smul,smul_dotProduct,add_dotProduct,dotProduct_add,inner]
  ring

theorem child_cos (i j k:E) (h:j≠k) {ε:ℝ} (hp:0<ε) (hu:ε<1/2):
    1/4<child ε i j ⬝ᵥ child ε i k ∧ child ε i j ⬝ᵥ child ε i k<1:=by
  have lo:=cone_pos ε
  have y:=cone_sq ε
  have p:0<ε^4:=by positivity
  have u:ε^4<1:=lt_trans (pow_lt_pow_left₀ hu hp.le (by decide:4≠0)) (by norm_num)
  have hax:1/4<(coneScale ε)⁻¹ ∧ (coneScale ε)⁻¹<1:=by
    have o:1<coneScale ε:=by nlinarith
    have t:coneScale ε<4:=by nlinarith
    rw [←one_div,lt_div_iff₀ lo,div_lt_iff₀ lo];constructor <;> linarith
  by_cases ij:i=j
  · subst j;rw [prod_axis _ _ _ h];exact hax
  by_cases ik:i=k
  · subst k;rw [dotProduct_comm,prod_axis _ _ _ ij];exact hax
  rw [prod_arms _ _ _ _ ij ik h,lt_div_iff₀ (sq_pos_of_pos lo),div_lt_iff₀ (sq_pos_of_pos lo)]
  constructor <;> nlinarith

theorem multiplier_cont : Continuous multiplier:=by
  unfold multiplier coneScale;fun_prop (disch:=intros; positivity)

#print axioms child_sum
#print axioms child_cos
end
end LQG.Canonical.VarTetra
