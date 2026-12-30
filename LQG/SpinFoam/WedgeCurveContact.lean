import LQG.SpinFoam.CommonGroupVelocity
import LQG.SpinFoam.PhysicalWedgeSmooth

/-! Transport, not independent endpoint jets: both endpoints of a wedge
are bilinear in one spinor and their own moving matrices. Matching the
matrix first jets matches the true transported spinor and its independent
projective probe. Both are required for the phase Hessian. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter
open scoped Topology
noncomputable section

def matrixSmooth(F:ℝ→Mat2):Prop:=∀i j,ContDiff ℝ 2 (fun t=>F t i j)
def endPath(F G:ℝ→Mat2)(z:ℝ→Spinor)(t:ℝ):Ends:=(act (F t) (z t),act (G t) (z t))

theorem act_jet {F:ℝ→Mat2}{V:Mat2}(dF:matrixJet F V){z:ℝ→Spinor}{v:Spinor}(dz:HasDerivAt z v 0):
    HasDerivAt (fun t=>act (F t) (z t)) (act V (z 0)+act (F 0) v) 0:=by
  have row(i:Fin 2):HasDerivAt (fun t=> F t i 0*(z t).1+F t i 1*(z t).2)
      ((V i 0*(z 0).1+V i 1*(z 0).2)+(F 0 i 0*v.1+F 0 i 1*v.2)) 0:=by
    apply (((dF i 0).fun_mul dz.fst).fun_add ((dF i 1).fun_mul dz.snd)).congr_deriv;ring
  exact (row 0).prodMk (row 1)
theorem act_smooth{F:ℝ→Mat2}(h:matrixSmooth F){z:ℝ→Spinor}(u:ContDiff ℝ 2 z):ContDiff ℝ 2 (fun t=>act (F t) (z t)):=by
  have row(i:Fin 2):ContDiff ℝ 2 (fun t=>F t i 0*(z t).1+F t i 1*(z t).2):=((h i 0).mul u.fst).add ((h i 1).mul u.snd)
  exact (row 0).prodMk (row 1)

structure JetMatch {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](g h:ℝ→E) where
  same:g 0=h 0
  velocity:E
  left:HasDerivAt g velocity 0
  right:HasDerivAt h velocity 0
  ls:ContDiffAt ℝ 2 g 0
  rs:ContDiffAt ℝ 2 h 0

structure MatrixMatch (F G:ℝ→Mat2) where
  same:F 0=G 0
  velocity:Mat2
  left:matrixJet F velocity
  right:matrixJet G velocity
  ls:matrixSmooth F
  rs:matrixSmooth G

def ends_match {F F' G G':ℝ→Mat2}(f:MatrixMatch F F')(g:MatrixMatch G G'){z:ℝ→Spinor}{v:Spinor}
    (sm:ContDiff ℝ 2 z)(dz:HasDerivAt z v 0):JetMatch (endPath F G z) (endPath F' G' z):=by
  have l:=(act_jet f.left dz).prodMk (act_jet g.left dz)
  have r:=(act_jet f.right dz).prodMk (act_jet g.right dz)
  exact ⟨by simp [endPath,f.same,g.same],_,l,by simpa only [←f.same,←g.same] using! r,
    ((act_smooth f.ls sm).prodMk (act_smooth g.ls sm)).contDiffAt,((act_smooth f.rs sm).prodMk (act_smooth g.rs sm)).contDiffAt⟩

def movingProbe (K:Ends→ℂ)(q:Ends×Ends):ℝ:=((fderiv ℝ K q.1 q.2)/K q.1).im
theorem moving_probe_diff{K:Ends→ℂ}{x v:Ends}(s:ContDiffAt ℝ 2 K x)(h:K x≠0):
  DifferentiableAt ℝ (movingProbe K) (x,v):=by
  have S:ContDiffAt ℝ 1 (fderiv ℝ K) x:=s.fderiv_right (by decide)
  have d:DifferentiableAt ℝ (fun q:Ends×Ends=>fderiv ℝ K q.1 q.2) (x,v):=(S.differentiableAt_one.comp (x,v) differentiableAt_fst).clm_apply differentiableAt_snd
  have k:DifferentiableAt ℝ (fun q:Ends×Ends=>(K q.1)⁻¹) (x,v):=((s.differentiableAt (by decide)).comp (x,v) differentiableAt_fst).inv h
  simpa only [movingProbe,div_eq_mul_inv,Function.comp_def,Complex.imCLM_apply] using! Complex.imCLM.differentiableAt.comp (x,v) (d.fun_mul k)

theorem moving_probe_contact {K:Ends→ℂ}{x y u v:ℝ→Ends}(m:JetMatch x y)(p:JetMatch u v)(s:ContDiffAt ℝ 2 K (x 0))(nz:K (x 0)≠0):
  deriv (fun t=>movingProbe K (x t,u t)) 0=deriv (fun t=>movingProbe K (y t,v t)) 0:=by
  have l:=m.left.prodMk p.left;have r:=m.right.prodMk p.right
  have e:(x 0,u 0)=(y 0,v 0):=Prod.ext m.same p.same
  have h:HasFDerivAt (movingProbe K) (fderiv ℝ (movingProbe K) (x 0,u 0)) (x 0,u 0):=(moving_probe_diff s nz).hasFDerivAt
  have h':HasFDerivAt (movingProbe K) (fderiv ℝ (movingProbe K) (x 0,u 0)) (y 0,v 0):=e ▸ h
  exact (h.comp_hasDerivAt 0 l).deriv.trans (h'.comp_hasDerivAt 0 r).deriv.symm

#print axioms ends_match
#print axioms moving_probe_contact
end
end LQG.SpinFoam.GroupHessian
