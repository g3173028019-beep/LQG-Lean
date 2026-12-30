import LQG.Canonical.ClockMixedThreshold
/-! Restricted positive-spectrum versus absolute-value continuation of the
AALM square root, two distinct finite prescriptions once a populated
negative level exists. Neither continuation is postulated by the paper. -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def obs(p:InputData)(f:ℝ→ℝ):Mat (B⊕Rows):=(symmetric p.β p.κ₁ p.κ₄ p.κ₆ p.c₄ p.c₆).cfc f
def expectation(p:InputData)(f:ℝ→ℝ)(w:B→ℂ):ℂ:=star (vacuum w) ⬝ᵥ(p.obs f*ᵥvacuum w)
namespace Roots
variable {p:InputData} (r:p.Roots)
theorem expectation_formula (f:ℝ→ℝ) (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    p.expectation f w=((∑i:Fin 4,r.prob i*f (r.value i):ℝ):ℂ):=r.functional _ w hw u hg
theorem negative_probability (neg:r.value 0<0) (pos:∀i:Fin 4,i≠0→0<r.value i)
    (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    p.expectation (fun x=>if x<0 then 1 else 0) w=(r.prob 0:ℂ) ∧
    0<r.prob 0 ∧ r.prob 0<1:=by
  refine ⟨?_,p.fractional _ (r.off 0) hg⟩
  rw [r.expectation_formula _ w hw u hg];congr 1
  rw [sum_eq_single 0]
  · simp [neg]
  · intro i _ hi;simp [(pos i hi).not_gt]
  · simp
theorem abs_vs_positive (neg:r.value 0<0) (pos:∀i:Fin 4,i≠0→0<r.value i)
    (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    p.expectation (fun x=>Real.sqrt |x|) w-p.expectation Real.sqrt w=
      ((r.prob 0*Real.sqrt (-r.value 0):ℝ):ℂ) ∧ 0<r.prob 0*Real.sqrt (-r.value 0):=by
  refine ⟨?_,mul_pos (p.fractional _ (r.off 0) hg).1 (Real.sqrt_pos.mpr (neg_pos.mpr neg))⟩
  rw [r.expectation_formula _ w hw u hg,r.expectation_formula _ w hw u hg,←Complex.ofReal_sub,←sum_sub_distrib]
  congr 1;rw [sum_eq_single 0]
  · simp [abs_of_neg neg,Real.sqrt_eq_zero_of_nonpos neg.le]
  · intro i _ hi;simp [abs_of_pos (pos i hi)]
  · simp
theorem excess_of_positive_part (neg:r.value 0<0) (pos:∀i:Fin 4,i≠0→0<r.value i)
    (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    p.expectation (fun x=>max x 0) w=(p.old-r.prob 0*r.value 0:ℝ) ∧
    p.old<p.old-r.prob 0*r.value 0:=by
  have hprob:0<r.prob 0:=(p.fractional _ (r.off 0) hg).1
  refine ⟨?_,by linarith only [mul_neg_of_pos_of_neg hprob neg]⟩
  rw [r.expectation_formula _ w hw u hg];apply congrArg (fun t:ℝ=>(t:ℂ))
  have h:∑i:Fin 4,(r.prob i*max (r.value i) 0-r.prob i*r.value i)= -(r.prob 0*r.value 0):=by
    rw [sum_eq_single 0]
    · simp [max_eq_right neg.le]
    · intro i _ hi;simp [max_eq_left (pos i hi).le]
    · simp
  rw [sum_sub_distrib,r.first_moment w hw u hg] at h;linarith
#print axioms negative_probability
#print axioms abs_vs_positive
#print axioms excess_of_positive_part
end Roots
end
end LQG.Canonical.ChildOpen.InputData
