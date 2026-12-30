import LQG.SpinFoam.VertexGroupHessian
import LQG.SpinFoam.InvariantGroupRigidity

/-! Reconstruct a single actual SL₂(C)/CP¹ vertex chart for an arbitrary
critical coherent datum. The two endpoint frames and the common projective
ray are recovered from the given nonzero spinors and stationary equations.
No Hessian, inverse or normal-rank premise is part of this construction. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset Laplace
open scoped Matrix ComplexConjugate
noncomputable section

structure CriticalConfiguration where
  D:VertexDatum
  saturates:∀e,faceRatio D e=1
  angular:spinorCritical D
  positive:∀e,0<D.twoSpin e
namespace CriticalConfiguration
variable (S:CriticalConfiguration)
def scaleS(e:Face):ℂ:=Classical.choose (singular_pair (S.D.nonzero e) (S.D.unitFront e) (S.D.unitBack e) (S.saturates e) (S.angular e))
theorem regular(e:Face):S.scaleS e≠0:=(Classical.choose_spec (singular_pair (S.D.nonzero e) (S.D.unitFront e) (S.D.unitBack e) (S.saturates e) (S.angular e))).1
def atlas(e:Face):WedgeAtlas:=
  ⟨S.D.frame e.1.1*unitAxes _ (S.D.unitFront e),S.D.front e,S.D.back e,S.D.unitFront e,S.D.unitBack e,
   1,conj (S.scaleS e),one_ne_zero,by simpa using S.regular e⟩
theorem target_diag(e:Face):
   (unitAxes _ (S.D.unitFront e))⁻¹*((S.D.frame e.1.1)⁻¹*S.D.frame e.1.2)*unitAxes (antipode (S.D.back e)) ((sizeSq_antipode _).trans (S.D.unitBack e))=Laplace.diagonal (S.scaleS e) (S.regular e):=by
  have d:=Classical.choose_spec (singular_pair (S.D.nonzero e) (S.D.unitFront e) (S.D.unitBack e) (S.saturates e) (S.angular e))
  exact diagonal_for_pair _ (S.D.unitFront e) ((sizeSq_antipode _).trans (S.D.unitBack e)) (S.regular e) d.2.1 d.2.2
def left(e:Face)(V:Mat2)(tr:V.trace=0):MatrixMatch ((S.atlas e).leftM V) (commonMatrix (S.D.frame e.1.1) V):=
  (node_match _ _ (S.D.unitFront e) one_ne_zero V tr (zero_source _ _ _ _)).swap
def right(e:Face)(V:Mat2)(tr:V.trace=0):MatrixMatch ((S.atlas e).rightM V) (commonMatrix (S.D.frame e.1.2) V):=
  (node_match _ _ ((sizeSq_antipode _).trans (S.D.unitBack e)) (S.atlas e).c V tr
     (zero_target (S.D.unitFront e) (S.D.unitBack e) (S.regular e) (S.target_diag e) _)).swap

def M(i:Tet)(q:LieDomain):Mat2:=(S.D.frame i).valᴴ*raw 1 (readTriple (node q i)) 1
def ray(e:Face)(q:LieDomain):Spinor:=cutRay (S.atlas e).P (q.2 e) 1
def ends(e:Face)(q:LieDomain):Ends:=(act (S.M e.1.1 q) (S.ray e q),act (S.M e.1.2 q) (S.ray e q))
theorem M_line(i:Tet)(v:LieDomain)(t:ℝ):S.M i (t • v)=commonMatrix (S.D.frame i) (velocity v i) t:=by
  rw [M,node_smul,model_line,commonMatrix,velocity,read_lie]
theorem ray_line(e:Face)(v:LieDomain)(t:ℝ):S.ray e (t • v)=cutRay (S.atlas e).P (v.2 e) t:=by simp [ray,cutRay,sharedRay,Complex.real_smul]
theorem run_line(e:Face)(v:LieDomain)(t:ℝ):S.ends e (t • v)=endPath (commonMatrix (S.D.frame e.1.1) (velocity v e.1.1)) (commonMatrix (S.D.frame e.1.2) (velocity v e.1.2)) (cutRay (S.atlas e).P (v.2 e)) t:=by
  simp only [ends,S.M_line,S.ray_line,endPath]
theorem mixed_path (n e:Face)(v:LieDomain)(t s:ℝ)(z:ℂ):S.ends n (t • v+s • projectiveProbe e z)=
    observed (commonMatrix (S.D.frame n.1.1) (velocity v n.1.1)) (commonMatrix (S.D.frame n.1.2) (velocity v n.1.2))
      (S.atlas n).P (v.2 n) (if n=e then z else 0) t s:=by
  have E:((t • v+s • projectiveProbe e z).2 n)=(t:ℂ)*v.2 n+(s:ℂ)*(if n=e then z else 0):=by
    simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,projectiveProbe,Complex.real_smul]
  have Mr(i:Tet):S.M i (t • v+s • projectiveProbe e z)=S.M i (t • v):=by rw [M,M,nodes_probe]
  simp only [ends,Mr,S.M_line,observed,ray,cutRay,sharedRay,ofReal_one,ofReal_zero,one_mul,zero_mul,add_zero,E]
theorem base(e:Face):S.ends e 0=(S.atlas e).ends 0 0 0 0:=by
  have h:=S.run_line e (0:LieDomain) 0
  simp only [zero_smul] at h;rw [h];unfold WedgeAtlas.ends endPath
  rw [(S.left e 0 (by simp)).same,(S.right e 0 (by simp)).same,common_origin,common_origin,common_origin,common_origin];rfl
theorem ends_smooth(e:Face):ContDiff ℝ 2 (S.ends e):=by
  have MM (i:Tet)(a b:Fin 2):ContDiff ℝ 2 (fun q:LieDomain=>S.M i q a b):=by
    simpa only [M,mul_apply] using! (ContDiff.sum (s:=univ) (fun j _=>contDiff_const.mul ((raw_param_smooth j b).comp (node_smooth i))))
  have Z:ContDiff ℝ 2 (fun q:LieDomain=>q.2 e):=(contDiff_apply ℝ _ e).comp contDiff_snd
  have R:ContDiff ℝ 2 (S.ray e):=by apply ContDiff.prodMk <;>fun_prop (disch:=aesop)
  have one(i:Tet):ContDiff ℝ 2 (fun q:LieDomain=>act (S.M i q) (S.ray e q)):=by
    exact (((MM i 0 0).mul R.fst).add ((MM i 0 1).mul R.snd)).prodMk (((MM i 1 0).mul R.fst).add ((MM i 1 1).mul R.snd))
  exact (one e.1.1).prodMk (one e.1.2)

#print axioms target_diag
#print axioms mixed_path
#print axioms ends_smooth
end CriticalConfiguration
end
end LQG.SpinFoam.GroupHessian
