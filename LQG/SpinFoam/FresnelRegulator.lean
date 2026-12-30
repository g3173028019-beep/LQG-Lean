import LQG.SpinFoam.HessianBasisMatrix

/-! Abel regulator for the genuinely oscillatory coupled saddle. Although
the physical real attenuation may have flat directions, its complex
symmetric Hessian has dissipative Hermitian part. The regulated Gaussian
is therefore absolutely convergent in every real oriented basis. -/
namespace LQG.SpinFoam.Fresnel
open Complex Finset Matrix Module MeasureTheory GroupHessian
open scoped Matrix ComplexConjugate BigOperators Topology
noncomputable section
variable {ι E:Type*}[Fintype ι][DecidableEq ι][NormedAddCommGroup E][NormedSpace ℝ E]
def tested(A:Matrix ι ι ℂ)(z:ι→ℂ):ℂ:=∑ i,conj (z i)*(A *ᵥ z) i
def mass(z:ι→ℂ):ℝ:=∑i,normSq (z i)
def damping(δ:ℝ)(H:Matrix ι ι ℂ):Matrix ι ι ℂ:=(δ:ℂ) • 1-H
def coercive(δ:ℝ)(A:Matrix ι ι ℂ):Prop:=∀z:ι→ℂ,δ*mass z≤(tested A z).re

theorem coordinates_other(H:E→L[ℝ] E→L[ℝ] ℂ)(b:Basis ι ℝ E)(r:ι→ℝ)(u:E):
    H u (injectReal b r)=∑ i,(r i:ℂ)*H u (b i):=by
  rw [injectReal,b.equivFun_symm_apply,map_sum];simp only [map_smul,Complex.real_smul]
theorem complex_test(H:E→L[ℝ] E→L[ℝ] ℂ)(sym:∀x y,H x y=H y x)(b:Basis ι ℝ E)(z:ι→ℂ):
    let x:=injectReal b (fun i=>(z i).re)
    let y:=injectReal b (fun i=>(z i).im)
    tested (hessMatrix H b) z=H x x+H y y:=by
  dsimp only
  let x:=injectReal b (fun i=>(z i).re);let y:=injectReal b (fun i=>(z i).im)
  have c(t:ℂ):conj t=(t.re:ℂ)-(t.im:ℂ)*I:=by apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
  have row(i:ι):conj (z i)*(hessMatrix H b *ᵥ z) i=
    (z i).re*H x (b i)+(z i).im*H y (b i)+I*((z i).re*H y (b i)-(z i).im*H x (b i)):=by
    rw [c,←matrix_evaluates]
    change (↑(z i).re-↑(z i).im*I)*(H x (b i)+I*H y (b i))=_
    linear_combination -(↑(z i).im*H y (b i))*Complex.I_sq
  simp only [tested,row,sum_add_distrib,←mul_sum,sum_sub_distrib,←coordinates_other]
  change H x x+H y y+I*(H y x-H x y)=_
  rw [sym y x,sub_self,mul_zero,add_zero]

theorem damping_test(δ:ℝ)(A:Matrix ι ι ℂ)(z:ι→ℂ):tested (damping δ A) z=(δ*mass z:ℝ)-tested A z:=by
  simp only [tested,damping,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  congr 1
  simp only [mass,ofReal_mul,ofReal_sum, mul_sum]
  apply sum_congr rfl;intro i _;rw [Complex.normSq_eq_conj_mul_self];ring
theorem genuine_coercive(H:E→L[ℝ] E→L[ℝ] ℂ)(sym:∀x y,H x y=H y x)(negative:∀x,(H x x).re≤0)
    (b:Basis ι ℝ E)(δ:ℝ):coercive δ (damping δ (hessMatrix H b)):=by
  intro z;rw [damping_test,sub_re,ofReal_re,complex_test H sym b z,add_re]
  linarith [negative (injectReal b (fun i=>(z i).re)),negative (injectReal b (fun i=>(z i).im))]
theorem mass_nonneg(z:ι→ℂ):0 ≤ mass z:=sum_nonneg (fun _ _=>normSq_nonneg _)
theorem mass_eq_zero(z:ι→ℂ):mass z=0 ↔ z=0:=by
  constructor
  · intro h;funext i;exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _=>normSq_nonneg (z i))).mp h i (mem_univ _))
  · rintro rfl;simp [mass]
theorem det_nonzero_of_coercive{δ:ℝ}(pos:0<δ)(A:Matrix ι ι ℂ)(h:coercive δ A):A.det≠0:=by
  have ker(z:ι→ℂ)(e:A *ᵥ z=0):z=0:=by
    have q:=h z;simp only [tested,e,Pi.zero_apply,mul_zero,sum_const_zero,Complex.zero_re] at q
    apply (mass_eq_zero z).mp;by_contra! n
    have p:=lt_of_le_of_ne (mass_nonneg z) (Ne.symm n)
    linarith [mul_pos pos p]
  apply (A.isUnit_iff_isUnit_det.mp _).ne_zero
  apply mulVec_injective_iff_isUnit.mp;intro x y eq
  apply sub_eq_zero.mp;apply ker;rw [mulVec_sub,eq,sub_self]

#print axioms complex_test
#print axioms genuine_coercive
#print axioms det_nonzero_of_coercive
end
end LQG.SpinFoam.Fresnel
