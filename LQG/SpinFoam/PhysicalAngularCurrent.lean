import LQG.SpinFoam.AffinePhysicalParametrix
import LQG.SpinFoam.AffineProjectiveDirections
import LQG.SpinFoam.MultiplicativeWeightedIBP

/-! Differential identity for the full principal-series oscillatory
face in its actual affine coordinate. No inverse of a spin overlap or
of a chosen directional component at a zero appears. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian KernelIBP
open scoped ContDiff ComplexConjugate
noncomputable section
def Aparam(X Y:Frame)(u:ℂ):V:=make X Y (chart u)
def Kchart(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(u:ℂ):ℂ:=field n p X Y ξ η (chart u)
def up(v:ℂ):Spinor:=(0,v)
def symU (n:ℕ)(p:ℝ)(ξ χ w:Spinor)(R:V→ℝ)(x:V):ℂ:=Q ξ χ x*conj (J n p ξ χ w x)*(R x:ℂ)
def symA (n:ℕ)(p:ℝ)(ξ χ w:Spinor)(R:V→ℝ)(x:V):ℝ:=normSq (J n p ξ χ w x)*R x
theorem k_smooth(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor):ContDiff ℝ ∞ (Kchart n p X Y ξ η):=by
  rw [contDiff_iff_contDiffAt];intro u
  have ch:ContDiff ℝ ∞ chart:=contDiff_const.prodMk contDiff_id
  have A(G:Frame):ContDiff ℝ ∞ (fun v=>transport G (chart v)):=by
    have T:ContDiff ℝ ∞ (transport G):=by unfold transport;fun_prop
    exact T.comp ch
  change ContDiffAt ℝ ∞ ((fieldK n p ξ η) ∘ (fun v=> (transport X (chart v),transport Y (chart v)))) u
  exact (CriticalConfiguration.all_kernel n p ξ η (transport_ne_zero X (chart_ne u)) (transport_ne_zero Y (chart_ne u))).comp u ((A _).prodMk (A _)).contDiffAt
theorem Kfactor(n:ℕ)(p:ℝ)(X Y:Frame){z:Spinor}(nz:z≠(0,0))(ξ η:Spinor):
    field n p X Y ξ η z=phase p (transport X z) (transport Y z)*physicalQ X Y z ξ (antipode η)^n:=by
  have a:=angular_base (unitRay_norm (transport_ne_zero X nz)) (unitRay_norm (transport_ne_zero Y nz)) (mag_pos (transport_ne_zero X nz)) (mag_pos (transport_ne_zero Y nz)) ξ η
  rw [scale_mag (transport_ne_zero X nz),scale_mag (transport_ne_zero Y nz)] at a
  change phase _ _ _ * angular _ _ _ _ ^ n=_;rw [a];rfl
theorem affine_line(u v:ℂ)(t:ℝ):chart (u+(t:ℂ)*v)=spinLine (chart u) (up v) t:=by simp [chart,up,spinLine]
theorem coord_dir{f:ℂ→ℂ}(sf:ContDiff ℝ ∞ f)(u v:ℂ):dir f v u=deriv (fun t:ℝ=>f (u+(t:ℂ)*v)) 0:=by
  have lin:HasDerivAt (fun t:ℝ=>u+(t:ℂ)*v) v 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const v).const_add u
  have h:HasFDerivAt f (fderiv ℝ f u) (u+(0:ℂ)*v):=by simp;exact (sf.differentiable (by simp) u).hasFDerivAt
  exact (h.comp_hasDerivAt 0 lin).deriv.symm
theorem dirK(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(u v:ℂ):
    dir (Kchart n p X Y ξ η) v u=dK n p X Y (chart u) ξ η (up v):=by
  rw [coord_dir (k_smooth n p X Y ξ η)]
  change deriv (fun t:ℝ=>field n p X Y ξ η (chart (u+(t:ℂ)*v))) 0=deriv (directionalWedge n p X Y (chart u) (up v) ξ η) 0
  simp_rw [affine_line];rfl
theorem smoothU(n:ℕ)(p:ℝ)(ξ χ w:Spinor){R:V→ℝ}(sr:ContDiff ℝ ∞ R):ContDiff ℝ ∞ (symU n p ξ χ w R):=
  ((smoothQ ξ χ).mul (smConj (smoothJ n p ξ χ w))).mul (smLift sr)
theorem smoothA(n:ℕ)(p:ℝ)(ξ χ w:Spinor){R:V→ℝ}(sr:ContDiff ℝ ∞ R):ContDiff ℝ ∞ (symA n p ξ χ w R):=
  (normSqS.comp (smoothJ n p ξ χ w)).mul sr
theorem true_current(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(R:V→ℝ)(u v:ℂ):
    let x:=Aparam X Y u;let χ:=antipode η
    ((rlen X (chart u):ℂ)*rlen Y (chart u))*symU (n+1) p ξ χ (up v) R x*dir (Kchart (n+1) p X Y ξ η) v u =
      (symA (n+1) p ξ χ (up v) R x:ℂ)*Kchart (n+1) p X Y ξ η u:=by
  dsimp only
  rw [dirK]
  let z:=chart u;let x:=Aparam X Y u
  let E:=phase p (transport X z) (transport Y z);let q:=physicalQ X Y z ξ (antipode η);let j:=trueSymbol (n+1) p X Y z ξ (antipode η) (up v)
  have h:=bridge (chart_ne u) n p X Y ξ η (up v)
  change (rlen X z:ℂ)*rlen Y z*dK (n+1) p X Y z ξ η (up v)=E*q^n*j at h
  change (rlen X z:ℂ)*rlen Y z*(q*conj j*(R x:ℂ))*dK (n+1) p X Y z ξ η (up v)=((normSq j*R x:ℝ):ℂ)*field (n+1) p X Y ξ η z
  rw [Kfactor _ _ _ _ (chart_ne u),ofReal_mul,normSq_eq_conj_mul_self,pow_succ]
  change _=conj j*j*↑(R x)*(E*(q^n*q))
  linear_combination q*conj j*(R x:ℂ)*h
#print axioms Kfactor
#print axioms true_current
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
