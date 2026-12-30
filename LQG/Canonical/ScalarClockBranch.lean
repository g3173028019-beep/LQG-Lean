import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Positive massless-scalar clock branch of Alesci–Assanioussi–
Lewandowski–Mäkinen, arXiv:1504.02068v2 (II.14–22). The dimensionless
weight-one Kuchař density solves Markopoulou's strong-commutation PDE
(arXiv:gr-qc/9601038v2). Both nested radicals are differentiated;
the branch boundary is not asserted to be smooth. -/
namespace LQG.Canonical.ScalarClock
noncomputable section
def rad (h f:ℝ):ℝ:=Real.sqrt (h^2-f)
def value (h f:ℝ):ℝ:=Real.sqrt (-h+rad h f)
def regular (h f:ℝ):Prop:=h<0 ∧ f<h^2
def hSlope (h f:ℝ):ℝ:= -value h f/(2*rad h f)
def fSlope (h f:ℝ):ℝ:= -1/(4*value h f*rad h f)
theorem rad_pos {h f:ℝ}(u:regular h f):0<rad h f:=Real.sqrt_pos.2 (sub_pos.2 u.2)
theorem value_pos {h f:ℝ}(u:regular h f):0<value h f:=Real.sqrt_pos.2 (add_pos (neg_pos.2 u.1) (rad_pos u))
theorem rad_sq {h f:ℝ}(u:regular h f):(rad h f)^2=h^2-f:=Real.sq_sqrt (sub_nonneg.2 u.2.le)
theorem value_sq {h f:ℝ}(u:regular h f):(value h f)^2= -h+rad h f:=Real.sq_sqrt ((add_pos (neg_pos.2 u.1) (rad_pos u)).le)
theorem material {H F:ℝ→ℝ}{x dh df:ℝ}(hh:HasDerivAt H dh x)(hf:HasDerivAt F df x)(u:regular (H x) (F x)):
    HasDerivAt (fun s=>value (H s) (F s)) (hSlope (H x) (F x)*dh+fSlope (H x) (F x)*df) x:=by
  have e:HasDerivAt (fun s=>rad (H s) (F s)) ((2*H x*dh-df)/(2*rad (H x) (F x))) x:=by
    simpa [rad] using (((hh.pow 2).sub hf).sqrt (sub_ne_zero.mpr u.2.ne'))
  have v:=((hh.neg.add e).sqrt (ne_of_gt (add_pos (neg_pos.2 u.1) (rad_pos u))))
  apply HasDerivAt.congr_deriv v
  change (-dh+(2*H x*dh-df)/(2*rad (H x) (F x)))/(2*value (H x) (F x))=_
  unfold hSlope fSlope
  field_simp [(value_pos u).ne',(rad_pos u).ne']
  nlinarith [congrArg (fun z:ℝ=>dh*z) (value_sq u)]
theorem weight_one {h f:ℝ}(u:regular h f):
    (hSlope h f)^2+2*value h f*fSlope h f-4*f*(fSlope h f)^2=0:=by
  have t:(value h f)^2*(rad h f+h)= -f:=by rw [value_sq u];nlinarith [rad_sq u]
  unfold hSlope fSlope;field_simp [(value_pos u).ne',(rad_pos u).ne']
  nlinarith [t,value_sq u,rad_sq u,congrArg (fun y:ℝ=>y^2) (value_sq u),
    congrArg (fun y:ℝ=>y*rad h f) (value_sq u)]
#print axioms material
#print axioms weight_one
end
end LQG.Canonical.ScalarClock
