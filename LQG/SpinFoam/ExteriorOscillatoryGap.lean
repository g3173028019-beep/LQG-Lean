import LQG.SpinFoam.ExteriorFaceSelection
import LQG.SpinFoam.PhysicalKernelLoss

/-! A genuine uniform nonstationarity/attenuation estimate on the full
noncompact exterior, not just on exact real saturation. Every unit choice
of the ten CP¹ variables is included. The positive symbols are actual
unlogged derivatives in the two real Hopf-horizontal directions, after
stable radial weighting. Neither a tail integral nor a stationary-phase
expansion is inferred here without repeated weighted integration by parts. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian Benchmark
noncomputable section
def scaledLoss(n:ℕ)(p:ℝ)(X Y:Frame)(z ξ η:Spinor):ℝ:=
  1-‖faceK n p X Y z ξ η‖+rlen X z*rlen Y z*(‖dK n p X Y z ξ η (antipode z)‖+‖dK n p X Y z ξ η (scale I (antipode z))‖)
theorem scaled_bounds(n:ℕ)(p:ℝ)(X Y:Frame){z ξ η:Spinor}(uz:sizeSq z=1)(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    kernelLoss n p ξ (antipode η) (make X Y z)≤ scaledLoss (n+1) p X Y z ξ η:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  let q:=‖physicalQ X Y z ξ (antipode η)‖;let w:=antipode z
  have ql:q≤1:=Qle X Y nz ux uy
  have lp:q^(n+1)≤q:=by rw [pow_succ];exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ql)
  have h(v:Spinor):q^n*‖trueSymbol (n+1) p X Y z ξ (antipode η) v‖=rlen X z*rlen Y z*‖dK (n+1) p X Y z ξ η v‖:=by
    have D:=congrArg norm (bridge nz n p X Y ξ η v)
    simpa only [q,dK,norm_mul,norm_pow,phase_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rlen_pos X nz),abs_of_pos (rlen_pos Y nz)] using D.symm
  change |1-q|+q^n*(‖trueSymbol _ _ _ _ _ _ _ w‖+‖trueSymbol _ _ _ _ _ _ _ (scale I w)‖)≤_
  rw [abs_of_nonneg (sub_nonneg.mpr ql),mul_add,h,h,scaledLoss,face_norm _ _ _ _ nz]
  change _ ≤ 1-q^(n+1)+rlen X z*rlen Y z*(_+_)
  rw [mul_add];linarith
theorem finite_floor{ι:Type*}[Fintype ι](i0:ι)(d:ι→ℝ)(pos:∀i,0<d i):∃z:ℝ,0<z ∧ ∀i,z≤d i:=by
  classical
  let Z:=Finset.univ.image d
  have ne:Z.Nonempty:=⟨d i0,Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,rfl⟩⟩
  have zz:0<Z.min' ne:=by obtain ⟨i,_,h⟩:=Finset.mem_image.mp (Z.min'_mem ne);rw [←h];exact pos i
  exact ⟨_,zz,fun i=>Z.min'_le _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
attribute [local irreducible] scaledLoss kernelLoss discrepancy
set_option maxHeartbeats 380000 in
theorem whole_exterior(D:VertexDatum)(p:Face→ℝ)(n:Face→ℕ)(sat:∀e,faceRatio D e=1)(ang:spinorCritical D)(cov:RapidityCover D.frame):
    ∃c B:ℝ,0<c ∧ 0<B ∧ ∀(X:Tet→Frame)(z:Face→Spinor),X 0=1→(∀e,sizeSq (z e)=1)→(∃i:Fin 4,B≤‖entries (X i.succ)‖)→
      ∃e:Face,c≤ scaledLoss (n e+1) (p e) (X e.1.1) (X e.1.2) (z e) (D.front e) (D.back e):=by
  classical
  obtain ⟨ε,B,ep,bp,selectF⟩:=select_exterior D sat ang cov
  choose d pos test using fun e:Face=>uniform_actual (n e) (p e) (D.unitFront e) ((sizeSq_antipode _).trans (D.unitBack e)) ε ep
  obtain ⟨c,cp,le⟩:=finite_floor (⟨(0,1),by decide⟩:Face) d pos
  refine ⟨c,B,cp,bp,?_⟩
  intro X z base uz large
  obtain ⟨e,obs⟩:=selectF X z base large
  have H:=test e (faceDraw D X z e) (make_box _ _ (uz e)) (make_good _ _ (uz e)) obs.le
  exact ⟨e,(le e).trans (H.trans (scaled_bounds (n e) (p e) _ _ (uz e) (D.unitFront e) (D.unitBack e)))⟩
theorem actual_benchmark(p:Face→ℝ):
    ∃c B:ℝ,0<c ∧ 0<B ∧ ∀(X:Tet→Frame)(z:Face→Spinor),X 0=1→(∀e,sizeSq (z e)=1)→(∃i:Fin 4,B≤‖entries (X i.succ)‖)→
      ∃e:Face,c≤ scaledLoss (data.twoSpin e) (p e) (X e.1.1) (X e.1.2) (z e) (data.front e) (data.back e):=by
  have H:=whole_exterior data p (fun e=>data.twoSpin e-1) (fun e=>(Benchmark.wedge e).saturates) (fun e=>(Benchmark.wedge e).critical) benchmark_cover
  simpa only [Nat.sub_add_cancel (benchmark_positive _)] using H
#print axioms whole_exterior
#print axioms actual_benchmark
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
