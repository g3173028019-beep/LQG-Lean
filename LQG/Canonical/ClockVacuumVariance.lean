import LQG.Canonical.ChildVacuumSpectralMeasure
/-! Quadratic moment and strict dispersion of the actual AALM positive-part
square root in a normalized Gauss parent, at zero/one special-loop cutoff.
Here the positivity assumption concerns only levels populated by the parent,
not the entire magnetic matrix and not the untruncated vertex. -/
namespace LQG.Canonical.ChildOpen.InputData.Roots
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
variable {p:InputData} (r:p.Roots)
def meanRoot:ℝ:=∑i:Fin 4,r.prob i*Real.sqrt (r.value i)
theorem first_moment (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    ∑i:Fin 4,r.prob i*r.value i=p.old:=by
  have f:star (vacuum w) ⬝ᵥ(p.matrix*ᵥvacuum w)=((∑i:Fin 4,r.prob i*r.value i:ℝ):ℂ):=by
    conv_lhs=>right; right; rw [r.resolution w hw u hg]
    simp only [Matrix.mulVec_sum,mulVec_smul,p.secular_state _ (r.off _) (r.root _) w hw,
      dotProduct_sum,dotProduct_smul,smul_eq_mul,p.old_overlap_one _ w u,mul_one,
      Complex.ofReal_sum,Complex.ofReal_mul]
  have hcol:=first_column p.β p.κ₁ p.κ₄ p.κ₆ p.c₄ p.c₆ w hw
  change p.matrix*ᵥvacuum w=Sum.elim ((p.old:ℂ) •w) (bornVec p.κ₁ w) at hcol
  rw [hcol,vacuum,Function.star_sumElim,sumElim_dotProduct_sumElim] at f
  simp only [star_zero,zero_dotProduct,add_zero,dotProduct_smul,smul_eq_mul,u,mul_one,id_eq] at f
  exact Complex.ofReal_injective f.symm
theorem root_variance (pos:∀i,0<r.value i) (w:B→ℂ) (hw:gauss leg w)
    (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    p.old-r.meanRoot^2=∑i:Fin 4,r.prob i*(Real.sqrt (r.value i)-r.meanRoot)^2:=by
  have a:=r.first_moment w hw u hg
  have b:=r.total_mass w hw u hg
  have t(i:Fin 4):r.prob i*(Real.sqrt (r.value i)-r.meanRoot)^2=
      r.prob i*r.value i-2*r.meanRoot*(r.prob i*Real.sqrt (r.value i))+r.meanRoot^2*r.prob i:=by
    rw [←Real.sq_sqrt (pos i).le]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  simp_rw [t];rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,a,b]
  change p.old-r.meanRoot^2=p.old-2*r.meanRoot*r.meanRoot+r.meanRoot^2*1
  ring
theorem strict_root (pos:∀i,0<r.value i) (w:B→ℂ) (hw:gauss leg w)
    (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):0<r.meanRoot ∧ r.meanRoot<Real.sqrt p.old:=by
  have hp(i:Fin 4):0<r.prob i:=(p.fractional _ (r.off i) hg).1
  have h0:0<r.meanRoot:=Finset.sum_pos (fun i _=>mul_pos (hp i) (Real.sqrt_pos.mpr (pos i))) univ_nonempty
  have distinct:Real.sqrt (r.value 0)<Real.sqrt (r.value 3):=
    Real.sqrt_lt_sqrt (pos 0).le (r.increasing (by decide: (0:Fin 4)<3))
  have diff:∃i:Fin 4,Real.sqrt (r.value i)≠r.meanRoot:=by
    by_contra! h
    exact distinct.ne ((h 0).trans (h 3).symm)
  obtain ⟨j,hj⟩:=diff
  have var:0<∑i:Fin 4,r.prob i*(Real.sqrt (r.value i)-r.meanRoot)^2:=
    Finset.sum_pos' (fun i _=>mul_nonneg (hp i).le (sq_nonneg _))
      ⟨j,mem_univ _,mul_pos (hp j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩
  rw [←r.root_variance pos w hw u hg] at var
  exact ⟨h0,(Real.lt_sqrt h0.le).mpr (by linarith)⟩
theorem physical_mean (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):
    let hh:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
    star (vacuum w) ⬝ᵥ(hh.cfc Real.sqrt*ᵥvacuum w)=(r.meanRoot:ℂ):=r.functional _ _ hw u hg
#print axioms first_moment
#print axioms root_variance
#print axioms strict_root
#print axioms physical_mean
end
end LQG.Canonical.ChildOpen.InputData.Roots
