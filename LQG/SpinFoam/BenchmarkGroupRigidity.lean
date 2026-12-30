import LQG.SpinFoam.BenchmarkAxisRanks

/-! Four independent sl₂(C) Lie velocities are 24 real degrees of
freedom after fixing the base tetrahedron. The *actual* Hermitian normals
of the stationary Lorentzian 5:2 simplex have trivial joint relative
centralizer modulo this common gauge; there is no free linear-closure
or generic-rank assumption. -/
namespace LQG.SpinFoam.GroupHessian
open Matrix Complex Benchmark
noncomputable section

def normalPair (X Y:Frame):Mat2:=(boostGram X).adjugate*boostGram Y
def sideNormalization:ℂ:=((Real.sqrt 22:ℝ):ℂ)⁻¹
theorem normal_scale_ne : sideNormalization≠0:=by unfold sideNormalization;exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:0<(22:ℝ))).ne')

theorem side_normal (i:Fin 4):boostGram (frames i.succ)=sideNormalization • sideHerm i:=by
  rw [frames_gram];change hermitianFour ((Real.sqrt 22)⁻¹ • sideN i)=_
  ext j k;fin_cases j <;> fin_cases k <;>
    simp [sideNormalization,sideHerm,hermitianFour,smul_eq_mul] <;> push_cast <;> ring

theorem base_normal : boostGram (frames 0)=1:=by
  rw [frames_gram];change hermitianFour baseN=1
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [hermitianFour,baseN,Matrix.one_apply]

theorem commute_rescale {X H:Mat2}{s:ℂ}(hs:s≠0)(h:X*(s • H)=(s • H)*X):X*H=H*X:=by
  rw [Matrix.mul_smul,Matrix.smul_mul] at h
  exact (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr hs)).mp h
theorem remove_trace (X H:Mat2)(s:ℂ)(h:X*H=H*X):
    X*(H-s • 1)=(H-s • 1)*X:=by rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,h]

theorem base_without_trace(i:Fin 4):sideHerm i-(5:ℂ) • 1=baseAxis i:=by
  ext j k;fin_cases j <;> fin_cases k <;> simp [sideHerm,sideN,baseAxis,hermitianFour,Matrix.one_apply,smul_eq_mul] <;> ring

theorem centralizes_base(i:Fin 4)(X:Mat2)(h:X*normalPair (frames 0) (frames i.succ)=normalPair (frames 0) (frames i.succ)*X):
    X*baseAxis i=baseAxis i*X:=by
  rw [normalPair,base_normal,adjugate_one,Matrix.one_mul,side_normal] at h
  rw [←base_without_trace];exact remove_trace _ _ _ (commute_rescale normal_scale_ne h)

theorem centralizes_shared(i j:Fin 4)(X:Mat2)
  (h:X*normalPair (frames i.succ) (frames j.succ)=normalPair (frames i.succ) (frames j.succ)*X):
    X*sharedAxis i j=sharedAxis i j*X:=by
  rw [normalPair,side_normal,side_normal,adjugate_smul] at h
  simp only [Fintype.card_fin, Nat.reduceSub,pow_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
  exact remove_trace _ _ _ ((IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr (mul_ne_zero normal_scale_ne normal_scale_ne))).mp h)

theorem gauge_fixed_axes (V:Tet→Mat2)(base:V 0=0)(tr:∀i,(V i).trace=0)
    (glue:∀i j:Tet,i<j → (V i-V j)*normalPair (frames i) (frames j)=normalPair (frames i) (frames j)*(V i-V j)):
    ∀i,V i=0:=by
  have each(i:Fin 4):V i.succ*baseAxis i=baseAxis i*V i.succ:=by
    apply centralizes_base
    have t:=glue 0 i.succ (show (0:Fin 5) < i.succ from Nat.zero_lt_succ i.val);simpa [base] using t
  have pair (i j:Fin 4)(h:i<j):V i.succ=0 ∧ V j.succ=0:=pair_velocities h _ _ (tr _) (tr _) (each _) (each _)
    (centralizes_shared _ _ _ (glue _ _ (Fin.succ_lt_succ_iff.mpr h)))
  have A:=pair 0 1 (by decide);have B:=pair 2 3 (by decide)
  intro i;fin_cases i
  · exact base
  · exact A.1
  · exact A.2
  · exact B.1
  · exact B.2

#print axioms centralizes_shared
#print axioms gauge_fixed_axes
end
end LQG.SpinFoam.GroupHessian
