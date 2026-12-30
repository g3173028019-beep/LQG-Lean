import LQG.SpinFoam.ReggeProjectiveMeasure
import LQG.SpinFoam.CriticalKernelBlowup

/-! Global C∞ regularity of K, not of log K. Every group matrix here has
determinant one and every affine spinor is nonzero. Zeros of the coherent
overlap cause no singularity in K, unlike log K. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Finset Filter
open scoped ContDiff Topology BigOperators ComplexConjugate
noncomputable section
variable (S:CriticalConfiguration)
theorem all_ends(e:Face):ContDiff ℝ ∞ (S.ends e):=by
  have N(i:Tet):ContDiff ℝ ∞ (fun q:LieDomain=>node q i):=by
    refine Fin.cases contDiff_const (fun j=>?_) i;exact (contDiff_apply ℝ _ j).comp contDiff_fst
  have rawS(a b:Fin 2):ContDiff ℝ ∞ (fun q:Triple=>raw 1 (readTriple q) 1 a b):=by
    fin_cases a <;>fin_cases b <;>simp [raw,readTriple,h,hi] <;>fun_prop
  have M(i:Tet)(a b:Fin 2):ContDiff ℝ ∞ (fun q:LieDomain=>S.M i q a b):=by
    simpa only [M,mul_apply] using! (ContDiff.sum (s:=univ) (fun j _=>contDiff_const.mul ((rawS j b).comp (N i))))
  have Z:ContDiff ℝ ∞ (fun q:LieDomain=>q.2 e):=(contDiff_apply ℝ _ e).comp contDiff_snd
  have R:ContDiff ℝ ∞ (S.ray e):=by apply ContDiff.prodMk <;>fun_prop (disch:=aesop)
  have endpoint(i:Tet):ContDiff ℝ ∞ (fun q:LieDomain=>act (S.M i q) (S.ray e q)):=by
    exact (((M i 0 0).mul R.fst).add ((M i 0 1).mul R.snd)).prodMk (((M i 1 0).mul R.fst).add ((M i 1 1).mul R.snd))
  exact (endpoint e.1.1).prodMk (endpoint e.1.2)

theorem all_kernel(n:ℕ)(p:ℝ)(ξ η:Spinor){x:Ends}(a:x.1≠(0,0))(b:x.2≠(0,0)):ContDiffAt ℝ ∞ (fieldK n p ξ η) x:=by
  have NN:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have size:ContDiff ℝ ∞ sizeSq:=(NN.comp contDiff_fst).add (NN.comp contDiff_snd)
  have H(ξ:Spinor):ContDiff ℝ ∞ (fun z=>herm z ξ):=by
    have c:ContDiff ℝ ∞ (fun t:ℂ=>conj t):=Complex.conjCLE.contDiff
    exact ((c.comp contDiff_fst).mul contDiff_const).add ((c.comp contDiff_snd).mul contDiff_const)
  let u(y:Ends):=sizeSq y.1;let v(y:Ends):=sizeSq y.2
  have U:ContDiffAt ℝ ∞ u x:=(size.comp contDiff_fst).contDiffAt
  have V:ContDiffAt ℝ ∞ v x:=(size.comp contDiff_snd).contDiffAt
  have A:0<u x:=sizeSq_pos a;have B:0<v x:=sizeSq_pos b
  have T:ContDiffAt ℝ ∞ (fun y=>Real.log (v y/u y)) x:=(V.div U A.ne').log (div_pos B A).ne'
  have phase:ContDiffAt ℝ ∞ (fun y=>Complex.exp (↑(p*Real.log (v y/u y))*I)) x:=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul T)).mul contDiffAt_const).cexp
  have den:ContDiffAt ℝ ∞ (fun y=>((Real.sqrt (u y*v y):ℝ):ℂ)) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((U.mul V).sqrt (mul_pos A B).ne')
  have nz:((Real.sqrt (u x*v x):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos A B)).ne'
  have hi:=Complex.conjCLE.contDiff.contDiffAt.comp x ((H (antipode η)).contDiffAt.comp x contDiffAt_snd)
  have ang:ContDiffAt ℝ ∞ (fun y:Ends=>LQG.SpinFoam.angular y.1 y.2 ξ η) x:=by
    simp only [LQG.SpinFoam.angular,div_eq_mul_inv,herm_swap (antipode η)]
    exact (((H ξ).contDiffAt.comp x contDiffAt_fst).mul hi).mul ((contDiffAt_inv (𝕜:=ℝ) nz).comp x den)
  exact phase.mul (ang.pow n)
attribute [local irreducible] ray ends movingFrame in
theorem relative_smooth(p:Face→ℝ):ContDiff ℝ ∞ (S.relative p):=by
  have one(e:Face):ContDiff ℝ ∞ (fun x=>S.K p e x/S.K p e 0):=by
    simp only [div_eq_mul_inv];apply ContDiff.mul _ contDiff_const
    rw [contDiff_iff_contDiffAt];intro x
    have z:=S.true_ray_ne e x;have l:=S.true_spins e x
    have t:(S.ends e x).1≠(0,0) ∧ (S.ends e x).2≠(0,0):=by rw [l];exact ⟨transport_ne_zero _ z,transport_ne_zero _ z⟩
    exact (all_kernel _ _ _ _ t.1 t.2).comp x (S.all_ends e).contDiffAt
  have allF(J:Finset Face):ContDiff ℝ ∞ (fun x=>∏e∈J,S.K p e x/S.K p e 0):=by
    induction J using Finset.induction_on with
    | empty=>simpa using (contDiff_const (c:=(1:ℂ)))
    | @insert e J notm ih=>simp only [Finset.prod_insert notm];exact (one e).mul ih
  exact allF univ
#print axioms relative_smooth
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
