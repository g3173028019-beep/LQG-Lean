import LQG.Canonical.ChildVacuumBasis
import LQG.Canonical.ChildSignWitness
/-! Complete parent vacuum spectral calculus of the populated
zero/one-special-loop graph compression. Its four point masses sum to
one and compute any real spectral function. In particular positive-part
square root is meaningful even when the vacuum samples negative levels;
it must not be confused with an everywhere Hermitian square root of
the original symmetric pre-root matrix. -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
namespace Roots
variable {p:InputData} (r:p.Roots)
def prob(i:Fin 4):ℝ:=(p.normalizer (r.value i))⁻¹
theorem resolution (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    vacuum w=∑i:Fin 4,(r.prob i:ℂ) •p.eigenstate (r.value i) w:=by
  have wn:w≠0:=by rintro rfl;simp at u
  obtain ⟨a,h⟩:=r.expands w hw wn
  have cross(i j:Fin 4):
      star (p.eigenstate (r.value i) w) ⬝ᵥp.eigenstate (r.value j) w=
        if i=j then (p.normalizer (r.value i):ℂ) else 0:=by
    by_cases ij:i=j
    · subst j;rw [if_pos rfl,p.eigen_gram _ _ hw u]
    · rw [if_neg ij,r.orthogonal i j ij _ hw]
  have old(i:Fin 4):star (p.eigenstate (r.value i) w) ⬝ᵥvacuum w=1:=by
    simp [eigenstate,packet,amplitudes,vacuum,Function.star_sumElim,sumElim_dotProduct_sumElim,u]
  have coef(i:Fin 4):a i=(r.prob i:ℂ):=by
    have h1:=congrArg (fun t=>star (p.eigenstate (r.value i) w) ⬝ᵥt) h
    rw [old] at h1
    simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,cross,mul_ite,mul_zero,Finset.sum_ite_eq,
      mem_univ,if_true] at h1
    change a i=((p.normalizer (r.value i))⁻¹:ℝ)
    push_cast;apply (eq_inv_of_mul_eq_one_left h1)
  rw [←h];simp only [coef]
theorem total_mass (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    ∑i:Fin 4,r.prob i=1:=by
  have eq:=congrArg (fun t=>star (vacuum w) ⬝ᵥt) (r.resolution w hw u hg)
  have old:star (vacuum w) ⬝ᵥvacuum w=1:=by simp [vacuum,Function.star_sumElim,sumElim_dotProduct_sumElim,u]
  simp only [old,dotProduct_sum,dotProduct_smul,smul_eq_mul,p.old_overlap_one _ w u,mul_one] at eq
  exact_mod_cast eq.symm
theorem functional (f:ℝ→ℝ) (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    let hh:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
    star (vacuum w) ⬝ᵥ(hh.cfc f*ᵥvacuum w)=((∑i:Fin 4,r.prob i*f (r.value i):ℝ):ℂ):=by
  intro hh
  have eig(i:Fin 4):hh.cfc f*ᵥp.eigenstate (r.value i) w=(f (r.value i):ℂ) •p.eigenstate (r.value i) w:=
    LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hh f _ _ (p.secular_state _ (r.off i) (r.root i) _ hw)
  conv_lhs=>right;right;rw [r.resolution _ hw u hg]
  simp only [Matrix.mulVec_sum,mulVec_smul,eig,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    p.old_overlap_one _ w u,mul_one,Complex.ofReal_sum,Complex.ofReal_mul]
end Roots
#print axioms Roots.resolution
#print axioms Roots.total_mass
#print axioms Roots.functional
end
end LQG.Canonical.ChildOpen.InputData
