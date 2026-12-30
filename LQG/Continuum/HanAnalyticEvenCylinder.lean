import LQG.Continuum.HanCylinderVacuumSpectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! A finite-cutoff canonical interpolation in one physical clock has
a positive real spectral representation, even without one-step PSD.
A uniform real bound at two flanking even lengths controls the whole
complex strip. No such volume-uniform bound is postulated or proved. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
variable {a b c m:ℕ}{t g:ℝ}
def active (L:CylinderLevels a b c m t g):Finset (Fin L.dim):=univ.filter (fun i=>L.value i≠0)
def spectralRate (L:CylinderLevels a b c m t g)(R D:ℝ)(i:Fin L.dim):ℝ:=D+log (|L.value i|/R)
def cylinderReal (L:CylinderLevels a b c m t g)(R D u:ℝ):ℝ:=∑i∈active L,exp (u*spectralRate L R D i)
def cylinderComplex (L:CylinderLevels a b c m t g)(R D:ℝ)(z:ℂ):ℂ:=
 ∑i∈active L,Complex.exp (z*(spectralRate L R D i:ℂ))
theorem analytic_cylinder (L:CylinderLevels a b c m t g)(R D:ℝ):Differentiable ℂ (cylinderComplex L R D):=by
  intro z
  unfold cylinderComplex
  exact DifferentiableAt.fun_sum (fun i _=>Complex.differentiableAt_exp.comp z (differentiableAt_id.mul_const _))
theorem real_cylinder (L:CylinderLevels a b c m t g)(R D u:ℝ):
 cylinderComplex L R D (u:ℂ)=(cylinderReal L R D u:ℂ):=by
  unfold cylinderComplex cylinderReal
  push_cast;rfl
theorem cylinder_amplification (L:CylinderLevels a b c m t g){R:ℝ}(rp:0<R)(D:ℝ){N:ℕ}(np:0<N):
 cylinderReal L R D (N:ℝ)=exp ((N:ℝ)*D)*excited L R N:=by
  classical
  unfold cylinderReal excited
  rw [mul_sum]
  apply Finset.sum_subset_zero_on_sdiff (s₁:=active L) (s₂:=univ) (Finset.subset_univ _) ?_ ?_
  · intro i h
    have z:L.value i=0:=by
      by_contra ne;exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    rw [z,abs_zero,zero_div,zero_pow np.ne',mul_zero]
  · intro i hi
    have nz:L.value i≠0:=(mem_filter.mp hi).2
    have p:=div_pos (abs_pos.mpr nz) rp
    unfold spectralRate;rw [mul_add,exp_add,exp_natCast_mul N (log _),exp_log p]
theorem spectral_strip (L:CylinderLevels a b c m t g)(R D u v:ℝ){z:ℂ}(lo:u ≤ z.re)(hi:z.re ≤ v):
 ‖cylinderComplex L R D z‖ ≤ cylinderReal L R D u+cylinderReal L R D v:=by
  classical
  unfold cylinderComplex cylinderReal
  rw [←sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply sum_le_sum;intro i _
  let k:=spectralRate L R D i
  have e:‖Complex.exp (z*(k:ℂ))‖=Real.exp (z.re*k):=by rw [Complex.norm_exp];simp
  rw [e];change exp (z.re*k) ≤ exp (u*k)+exp (v*k)
  by_cases p:0 ≤ k
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi p)).trans (le_add_of_nonneg_left (exp_pos _).le)
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right lo (le_of_not_ge p))).trans (le_add_of_nonneg_right (exp_pos _).le)
theorem physical_strip {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀a b c:ℕ,∃F:ℂ→ℂ,Differentiable ℂ F ∧
 let y:=fun n=>compensated (physicalPressure m t g h) (vbox a b c n)
   (rawBox (generators a b c n) (3*m+1) (t^3/4) g h)
 (∀n:ℕ,F (period n:ℂ)=(y n:ℂ)) ∧
 ∀n k:ℕ,∀z:ℂ,(period n:ℝ) ≤ z.re→z.re ≤ (period k:ℝ)→‖F z‖ ≤ y n+y k:=by
  filter_upwards [vacuum_excitation_split ht nt g hp,eventually_ge_atTop (1:ℕ)] with m H hm
  intro a b c
  obtain ⟨L⟩:=nonempty_levels ht a b c g hm
  obtain ⟨j,rp,_,_,S⟩:=H a b c L
  let R:=|L.value j|;let D:=log R-evenPressure m t g*(sliceCells a b c:ℝ)
  refine ⟨cylinderComplex L R D,analytic_cylinder L R D,?_⟩;intro y
  have finite(n:ℕ):cylinderReal L R D (period n:ℝ)=y n:=
    (cylinder_amplification L rp D (show 0<period n by unfold period;omega)).trans (S n).symm
  constructor
  · intro n;simpa only [Complex.ofReal_natCast,finite] using real_cylinder L R D (period n:ℝ)
  · intro n k z lo hi;simpa only [finite] using spectral_strip L R D _ _ lo hi
#print axioms physical_strip
end LQG.Continuum.HanBulk
