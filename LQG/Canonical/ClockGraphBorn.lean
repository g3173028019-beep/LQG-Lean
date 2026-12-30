import LQG.Canonical.ClockVertexEvolution
/-! The one-loop probability is the norm of all graph-changing child
components of the evolved state, not a projection onto one chosen
intertwiner. Their complementary old component is collinear with the
original Gauss state at every time. -/
namespace LQG.Canonical.ChildOpen.InputData.Roots
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
variable {p:InputData} (r:p.Roots)
private theorem star_scaled {α:Type} (c:ℂ) (v:α→ℂ):star (c •v)=star c •star v:=by
  funext x;simp [Pi.star_apply,smul_eq_mul,mul_comm]
private theorem born_coeff (i:Fin 4) (t:ℝ) (hg:p.κ₁≠0):
    let a:=(r.prob i:ℂ)*phase (Real.sqrt (r.value i)) t
    star a*(a*(p.normalizer (r.value i):ℂ))=(r.prob i:ℂ):=by
  have hp:0<r.prob i:=(p.fractional _ (r.off i) hg).1
  have hn:p.normalizer (r.value i)≠0:=by intro z;simpa [prob,z] using hp
  intro a
  calc
    _ = (r.prob i:ℂ)*((r.prob i:ℂ)*(p.normalizer (r.value i):ℂ))*
          (star (phase (Real.sqrt (r.value i)) t)*phase (Real.sqrt (r.value i)) t):=by
            simp only [a,star_mul,Complex.star_def,Complex.conj_ofReal];ring
    _ = _:=by rw [phase_unit];simp [prob, hn]
theorem norm_preserved (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0) (t:ℝ):
    star (r.wave w t) ⬝ᵥr.wave w t=1:=by
  have cross(i j:Fin 4):star (p.eigenstate (r.value i) w) ⬝ᵥp.eigenstate (r.value j) w=
      if i=j then (p.normalizer (r.value i):ℂ) else 0:=by
    by_cases ij:i=j
    · subst j;rw [if_pos rfl,p.eigen_gram _ _ hw u]
    · rw [if_neg ij,r.orthogonal i j ij _ hw]
  have each(i:Fin 4):
      ((r.prob i:ℂ)*phase (Real.sqrt (r.value i)) t)*(star ((r.prob i:ℂ)*phase (Real.sqrt (r.value i)) t)*(p.normalizer (r.value i):ℂ))=(r.prob i:ℂ):=by
    rw [mul_left_comm];exact r.born_coeff i t hg
  simp only [wave,star_sum,star_scaled,sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,cross,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,each]
  exact_mod_cast r.total_mass w hw u hg
def childPart(w:B→ℂ)(t:ℝ):Rows→ℂ:=fun j=>r.wave w t (.inr j)
theorem child_norm (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0) (t:ℝ):
    star (r.childPart w t) ⬝ᵥr.childPart w t=((1-Complex.normSq (r.amplitude t):ℝ):ℂ):=by
  have split:r.wave w t=Sum.elim (r.amplitude t •w) (r.childPart w t):=by
    funext j;cases j with
    | inl i=>exact congrFun (r.old_component w t) i
    | inr i=>rfl
  have n:=r.norm_preserved w hw u hg t
  rw [split,Function.star_sumElim,sumElim_dotProduct_sumElim,star_scaled,smul_dotProduct,dotProduct_smul] at n
  simp only [smul_eq_mul,u,mul_one,Complex.star_def,mul_comm (starRingEnd ℂ _),Complex.mul_conj] at n
  push_cast;linear_combination n
#print axioms norm_preserved
#print axioms child_norm
end
end LQG.Canonical.ChildOpen.InputData.Roots
