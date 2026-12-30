import LQG.Canonical.ChangingSpinNoncompact
/-! Exact measured first/second moments in the graph-changing history
tower. The Lorentzian response stays on the same spin graph; one minus
parent and two distinct Euclidean child histories contribute variance
5/24 in the paper's κ₁=2 units. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
theorem ket_inner(p q:Word):inner ℂ (ket p) (ket q)=if p=q then 1 else 0:=by
  rw [ket,lp.inner_single_left]
  by_cases h:p=q
  · subst q;rw [if_pos rfl,ket,lp.single_apply_self];simp
  · rw [if_neg h,ket,lp.single_apply_ne _ _ _ h,inner_zero_right]
private theorem four(g z:ℂ)(a c e:ℝ)(p0 p1 p2 p3:Word)
    (a01:p0≠p1)(a02:p0≠p2)(a03:p0≠p3)(a12:p1≠p2)(a13:p1≠p3)(a23:p2≠p3):
    ‖(g-z) •ket p0+((a:ℂ) •ket p1+(c:ℂ) •ket p2)+(e:ℂ) •ket p3‖^2=
    ‖g-z‖^2+‖(a:ℂ)‖^2+‖(c:ℂ)‖^2+‖(e:ℂ)‖^2:=by
  simp only [norm_add_sq (𝕜:=ℂ),inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    ket_inner,if_neg a01,if_neg a02,if_neg a03,if_neg a12,if_neg a13,if_neg a23,
    mul_zero,zero_add,add_zero,map_zero,norm_smul,ket_norm,mul_one];ring
theorem rate_sq:up^2+2*dn^2=5/24:=by
  have t:0<Real.sqrt 3:=Real.sqrt_pos.mpr (by norm_num)
  unfold up dn;field_simp
  nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2),Real.sq_sqrt (by norm_num:(0:ℝ)≤3)]
private theorem len(n:ℕ):(spine n).length=n:=by simp [spine]
private theorem sep(n:ℕ):spine (n+1)≠true::spine (n+1) ∧ spine (n+1)≠spine (n+2) ∧
    spine (n+1)≠spine n ∧ true::spine (n+1)≠spine (n+2) ∧
    true::spine (n+1)≠spine n ∧ spine (n+2)≠spine n:=by
  have ff:true::spine (n+1)≠spine (n+2):=by change true::spine (n+1)≠false::spine (n+1);simp
  refine ⟨?_,?_,?_,ff,?_,?_⟩
  all_goals intro h;have l:=congrArg List.length h;simp only [List.length_cons,len] at l;omega
theorem shifted_variance(n:ℕ)(g:ℝ)(z:ℂ):
    ‖column g (spine (n+1))-z •ket (spine (n+1))‖^2=‖(d g:ℂ)-z‖^2+5/24:=by
  obtain ⟨a,b,c,e,f,h⟩:=sep n
  rw [shifted_column,four _ _ _ _ _ _ _ _ _ a b c e f h]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith [rate_sq]
theorem mean(n:ℕ)(g:ℝ):inner ℂ (ket (spine (n+1))) (column g (spine (n+1)))=(d g:ℂ):=by
  obtain ⟨a,b,c,_,_,_⟩:=sep n
  rw [spine_column];simp only [inner_add_right,inner_smul_right,ket_inner,if_pos rfl,if_neg a,if_neg b,if_neg c,mul_one,mul_zero,add_zero];simp
#print axioms shifted_variance
#print axioms mean
end
end LQG.Canonical.ChangingSpinTree
