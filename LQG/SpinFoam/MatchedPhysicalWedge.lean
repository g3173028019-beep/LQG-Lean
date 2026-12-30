import LQG.SpinFoam.PhysicalMixedProbe

/-! Unitary endpoint recentering for the physical, group-coupled curvature
and mixed phase rows. The proof compares the complete spinor kernels
on the dense chart; equalities of derivatives are not assumed. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter Laplace
open scoped Topology
noncomputable section

structure WedgeAtlas where
  P:Frame
  ξ:Spinor
  η:Spinor
  f:sizeSq ξ=1
  b:sizeSq η=1
  A:ℂ
  B:ℂ
  a:A≠0
  c:B≠0

namespace WedgeAtlas
variable (J:WedgeAtlas)
def leftM(v:Mat2):ℝ→Mat2:=adaptedMatrix J.P (unitAxes J.ξ J.f) J.A v
def rightM(v:Mat2):ℝ→Mat2:=adaptedMatrix J.P (unitAxes (antipode J.η) ((sizeSq_antipode J.η).trans J.b)) J.B v
def ends(v u:Mat2)(w:ℂ):ℝ→Ends:=endPath (J.leftM v) (J.rightM u) (cutRay J.P w)
def jet(v:Mat2):Jet:=localVelocity (adjFrame J.P) v

theorem kernel_path(n:ℕ)(p:ℝ)(v u:Mat2)(w η:ℂ)(t s:ℝ):
  fieldK n p J.ξ J.η (observed (J.leftM v) (J.rightM u) J.P w η t s)=
    pairKernel n p J.A J.B (J.jet v) (J.jet u) w η t s:=by
  rw [observed,leftM,rightM,aligned_ends J.P J.f J.b J.a J.c]
  exact kernel_rotates n p J.f J.b _ _
theorem probe_path(n:ℕ)(p:ℝ)(v u:Mat2)(w η:ℂ):
  physicalTest (fieldK n p J.ξ J.η) (J.leftM v) (J.rightM u) J.P w η=
    probePhase n p J.A J.B (J.jet v) (J.jet u) w η:=by
  funext t;simp only [physicalTest,probePhase,kernel_path]

theorem rate_path(v u:Mat2)(w:ℂ)(t:ℝ):wedgeRatio (J.ends v u w t).1 (J.ends v u w t).2 J.ξ J.η=
  wedgeRatio (along J.A (J.jet v) w t 0 0) (along J.B (J.jet u) w t 0 0) north (reverseRay north):=by
  have e:=aligned_ends J.P J.f J.b J.a J.c v u w 0 t 0
  change J.ends v u w t=_ at e
  rw [e]
  simp only [wedgeRatio,projection,inverse_axes_size,source_herm,reverse_of_anti,jet]

theorem real_path(n:ℕ)(v u:Mat2)(w:ℂ):
   (fun t=>fieldReal n J.ξ J.η (J.ends v u w t))=
     coupledAction n J.A J.B J.a J.c (J.jet v) (J.jet u) w:=by
  funext t
  have TX:transport (frame J.A J.a (J.jet v) t) (1,(t:ℂ)*w)=along J.A (J.jet v) w t 0 0:=by simpa using true_transport J.a (J.jet v) w t 0 0
  have TY:transport (frame J.B J.c (J.jet u) t) (1,(t:ℂ)*w)=along J.B (J.jet u) w t 0 0:=by simpa using true_transport J.c (J.jet u) w t 0 0
  rw [fieldReal,coupledAction,lorentzRatio,TX,TY,J.rate_path]
theorem center_facts(v u:Mat2)(w:ℂ):
    (J.ends v u w 0).1≠(0,0) ∧ (J.ends v u w 0).2≠(0,0) ∧ wedgeRatio (J.ends v u w 0).1 (J.ends v u w 0).2 J.ξ J.η=1:=by
  have e:=aligned_ends J.P J.f J.b J.a J.c v u w 0 0 0
  change J.ends v u w 0=_ at e
  have a:along J.A (J.jet v) w 0 0 0≠(0,0):=along_nonzero J.a _ _ _
  have b:along J.B (J.jet u) w 0 0 0≠(0,0):=along_nonzero J.c _ _ _
  refine ⟨by rw [e];exact transport_ne_zero _ a,by rw [e];exact transport_ne_zero _ b,?_⟩
  rw [J.rate_path]
  simp [wedgeRatio,reverse_of_anti,projection,herm,sizeSq,along,north,(normSq_pos.mpr J.a).ne',(normSq_pos.mpr J.c).ne']

theorem compare_curvature(n:ℕ)(v u:Mat2)(w:ℂ){F G:ℝ→Mat2}
  (f:MatrixMatch (J.leftM v) F)(g:MatrixMatch (J.rightM u) G):
  deriv (deriv (fun t=>fieldReal n J.ξ J.η (endPath F G (cutRay J.P w) t))) 0=
    deriv (deriv (coupledAction n J.A J.B J.a J.c (J.jet v) (J.jet u) w)) 0:=by
  have M:=ends_match f g (cut_smooth J.P w) (cut_tangent J.P w)
  obtain ⟨a,b,z⟩:=J.center_facts v u w
  obtain ⟨s,k⟩:=real_peak_smooth n a b J.f J.b z
  rw [←J.real_path];exact (peak_second_contact M.same M.ls M.rs s k M.left M.right).symm
theorem compare_mixed(n:ℕ)(p:ℝ)(v u:Mat2)(w η:ℂ){F G:ℝ→Mat2}
  (f:MatrixMatch (J.leftM v) F)(g:MatrixMatch (J.rightM u) G):
  deriv (physicalTest (fieldK n p J.ξ J.η) F G J.P w η) 0=
    deriv (probePhase n p J.A J.B (J.jet v) (J.jet u) w η) 0:=by
  obtain ⟨a,b,s⟩:=J.center_facts v u w
  have nz:fieldK n p J.ξ J.η (J.ends v u w 0)≠0:=by
    have q:=coherentKernel_normSq n p (J.ends v u w 0).1 (J.ends v u w 0).2 J.ξ J.η
    change normSq (fieldK n p J.ξ J.η (J.ends v u w 0))=_ at q;rw [s,one_pow] at q;intro z;simp [z] at q
  rw [←J.probe_path n p v u w η];exact (probe_transfer f g J.P w η (kernel_smooth n p _ _ a b) nz).symm

#print axioms compare_curvature
#print axioms compare_mixed
end WedgeAtlas
end
end LQG.SpinFoam.GroupHessian
