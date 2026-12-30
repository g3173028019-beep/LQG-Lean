import LQG.Canonical.ChangingSpinMoments
/-! Real, symmetric matrix of the graph-changing constraint on its
finite graph core, including the root without a parent. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
def edge(p:Word):Word→ℝ
  | []=>0
  | b::s=>if p=s then hop p b else 0
def kernel(g:ℝ)(p q:Word):ℝ:=(if p=q then diag g p else 0)+edge p q+edge q p
theorem ket_coeff(p q:Word):ket p q=if p=q then 1 else 0:=by
  by_cases h:p=q
  · subst q;simp [ket,lp.single_apply_self]
  · rw [if_neg h,ket,lp.single_apply_ne _ _ _ (Ne.symm h)]
theorem ket_eval(p:Word)(x:H):inner ℂ (ket p) x=x p:=by rw [ket,lp.inner_single_left];simp
theorem parent_coeff(p q:Word):parent p q=(edge q p:ℂ):=by
  cases p with
  | nil=>rfl
  | cons b s=>
    change (hop s b:ℂ)*ket s q=_
    by_cases h:q=s
    · subst q;simp [ket_coeff,edge]
    · simp [ket_coeff,edge,h,Ne.symm h]
theorem birth_coeff(p q:Word):
 (hop p true:ℂ)*ket (true::p) q+(hop p false:ℂ)*ket (false::p) q=(edge p q:ℂ):=by
  cases q with
  | nil=>simp [ket_coeff,edge]
  | cons b s=>
    cases b<;>by_cases h:p=s <;>simp [ket_coeff,edge,h]
theorem column_coeff(g:ℝ)(p q:Word):column g p q=(kernel g p q:ℂ):=by
  change (diag g p:ℂ)*ket p q+((hop p true:ℂ)*ket (true::p) q+
    (hop p false:ℂ)*ket (false::p) q)+parent p q=_
  rw [birth_coeff,parent_coeff,ket_coeff];unfold kernel
  by_cases h:p=q <;>simp [h]
theorem kernel_sym(g:ℝ)(p q:Word):kernel g p q=kernel g q p:=by
  by_cases h:p=q
  · subst q;rfl
  · unfold kernel;rw [if_neg h,if_neg (Ne.symm h)];ring
theorem column_sym(g:ℝ)(p q:Word):inner ℂ (column g p) (ket q)=inner ℂ (ket p) (column g q):=by
  rw [←inner_conj_symm (𝕜:=ℂ) (column g p) (ket q),ket_eval,ket_eval,column_coeff,column_coeff,Complex.conj_ofReal,kernel_sym]
theorem core_sym(g:ℝ)(f h:Word→₀ℂ):
    inner ℂ (vertex g f) (synth h)=inner ℂ (synth f) (vertex g h):=by
  classical
  simp only [vertex,synth,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,column_sym]
#print axioms column_sym
#print axioms core_sym
end
end LQG.Canonical.ChangingSpinTree
