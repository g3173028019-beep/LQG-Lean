import LQG.SpinFoam.WedgeCurveContact

/-! Every second-variation probe now uses one globally perturbed physical
frame per tetrahedron. The adapted endpoint curve agrees with it to
first order in matrix entries, at the *identical physical* critical
point and spinor. No neighboring face gets an independent Lie velocity. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter Laplace
open scoped Topology ComplexConjugate
noncomputable section

theorem precompose_smooth(B:Mat2){F:ℝ→Mat2}(h:matrixSmooth F):matrixSmooth (fun t=>B*F t):=by
  intro i j;simpa only [Matrix.mul_apply] using! (ContDiff.sum (s:=Finset.univ) (fun k _=>contDiff_const.mul (h k j)))
theorem postcompose_smooth(B:Mat2){F:ℝ→Mat2}(h:matrixSmooth F):matrixSmooth (fun t=>F t*B):=by
  intro i j;simpa only [Matrix.mul_apply] using! (ContDiff.sum (s:=Finset.univ) (fun k _=>(h i k).mul contDiff_const))
theorem common_smooth(G:Frame)(V:Mat2):matrixSmooth (commonMatrix G V):=precompose_smooth G.valᴴ (raw_smooth 1 (readJet V))
theorem adapted_smooth(P U:Frame)(A:ℂ)(V:Mat2):matrixSmooth (adaptedMatrix P U A V):=postcompose_smooth (adjFrame P).val (precompose_smooth U.val (raw_smooth A (localVelocity (adjFrame P) V)))

theorem adj_action(G:Frame)(z:Spinor):act G.valᴴ z=transport G z:=by rfl
theorem common_origin(G:Frame)(V:Mat2):commonMatrix G V 0=G.valᴴ:=by
  rw [commonMatrix,raw_origin,show diagM 1=(1:Mat2) by ext i j;fin_cases i <;>fin_cases j <;>simp [diagM],Matrix.mul_one]
def node_match (G P:Frame){ξ:Spinor}(f:sizeSq ξ=1){A:ℂ}(a:A≠0)(V:Mat2)(tr:V.trace=0)
    (o:endFrame P (unitAxes ξ f) A a (localVelocity (adjFrame P) V) 0=G):
  MatrixMatch (commonMatrix G V) (adaptedMatrix P (unitAxes ξ f) A V):=by
  have same:G.valᴴ=adaptedMatrix P (unitAxes ξ f) A V 0:=by rw [←spin_frame_matrix P f a V 0,o]
  have form:G.valᴴ=(unitAxes ξ f).val*diagM A*(adjFrame P).val:=by simpa [adaptedMatrix,raw_origin] using same
  refine ⟨(common_origin ..).trans same,_,common_tangent G V tr,?_,common_smooth G V,adapted_smooth P (unitAxes ξ f) A V⟩
  rw [form];exact adapted_tangent _ _ _ _ tr

def cutRay(P:Frame)(w:ℂ)(t:ℝ):Spinor:=sharedRay P w 0 t 0
def cutProbe(P:Frame)(η:ℂ):Spinor:=transport P⁻¹ (0,η)
theorem ray_split(P:Frame)(w η:ℂ)(t s:ℝ):sharedRay P w η t s=spinLine (cutRay P w t) (cutProbe P η) s:=by
  apply Prod.ext <;> simp [sharedRay,cutRay,cutProbe,transport,spinLine] <;> ring
theorem cut_smooth(P:Frame)(w:ℂ):ContDiff ℝ 2 (cutRay P w):=by
  have T:ContDiff ℝ 2 (fun t:ℝ=>(t:ℂ)):=Complex.ofRealCLM.contDiff
  apply ContDiff.prodMk <;> simp only [cutRay,sharedRay,transport] <;>fun_prop
theorem cut_tangent(P:Frame)(w:ℂ):HasDerivAt (cutRay P w) (cutProbe P w) 0:=by
  have T:=(Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const w
  have f(a b:ℂ):HasDerivAt (fun t:ℝ=>a+b*((t:ℂ)*w)) (b*w) 0:=by simpa using! (T.const_mul b).const_add a
  unfold cutRay sharedRay;simpa [cutProbe,transport] using! (f (conj (P⁻¹.val 0 0)) (conj (P⁻¹.val 1 0))).prodMk (f (conj (P⁻¹.val 0 1)) (conj (P⁻¹.val 1 1)))

theorem aligned_ends (P:Frame){ξ η:Spinor}(f:sizeSq ξ=1)(b:sizeSq η=1){A B:ℂ}(a:A≠0)(c:B≠0)
    (V W:Mat2)(w μ:ℂ)(t s:ℝ):
   (act (adaptedMatrix P (unitAxes ξ f) A V t) (sharedRay P w μ t s),
    act (adaptedMatrix P (unitAxes (antipode η) ((sizeSq_antipode η).trans b)) B W t) (sharedRay P w μ t s))=
   (transport (unitAxes ξ f)⁻¹ (along A (localVelocity (adjFrame P) V) w t s μ),
    transport (unitAxes (antipode η) ((sizeSq_antipode η).trans b))⁻¹ (along B (localVelocity (adjFrame P) W) w t s μ)):=by
  rw [←spin_frame_matrix P f a,←spin_frame_matrix P ((sizeSq_antipode η).trans b) c,adj_action,adj_action,recover_end,recover_end]

#print axioms node_match
#print axioms cut_tangent
#print axioms aligned_ends
end
end LQG.SpinFoam.GroupHessian
