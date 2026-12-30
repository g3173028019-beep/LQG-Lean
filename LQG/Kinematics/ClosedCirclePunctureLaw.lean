import LQG.Kinematics.ClosedCircleReparametrizedLaw
/-! Genuine AL-invariant insertion on the *closed* analytic polar
circle. The independent cycle variable, not the endpoint frames, takes
the right kick at the incoming side of the seam. A change of lift puts
the puncture at any prescribed angle. The order of every group factor
is visible in the positive crossing formula. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle.Puncture
open MeasureTheory MeasureTheory.Measure
def origin:Phase:=⟨0,by constructor <;> norm_num⟩
def seam (k:SU2) (w:Sample):Sample:=(w.1,w.2*(w.1 origin*k⁻¹*(w.1 origin)⁻¹))
theorem seam_preserving (k:SU2):MeasurePreserving (seam k) law law:=by
  let f (u:Phase→SU2) (M:SU2):=M*(u origin*k⁻¹*(u origin)⁻¹)
  have mf:Measurable (Function.uncurry f):=by
    change Measurable (fun t:Sample=>t.2*(t.1 origin*k⁻¹*(t.1 origin)⁻¹));fun_prop
  exact (MeasurePreserving.id (Interval.framesLaw Phase)).skew_product (g:=f) mf
    (Filter.Eventually.of_forall (fun u=>(measurePreserving_mul_right H (u origin*k⁻¹*(u origin)⁻¹)).map_eq))
theorem open_arc (k:SU2) (w:Sample) (x y:Phase):
    transport (seam k w) x.val y.val=transport w x.val y.val:=by rw [within,within];rfl
theorem closing_arc (k:SU2) (w:Sample) (x y:Phase):
    transport (seam k w) x.val (y.val+1)=
    transport w x.val (origin.val+1)*k⁻¹*transport w origin.val y.val:=by
  rw [closing,closing,within];unfold seam;simp only [mul_assoc,inv_mul_cancel_left]
theorem seam_group (k h:SU2) (w:Sample):seam k (seam h w)=seam (k*h) w:=by
  apply Prod.ext;rfl
  change w.2*(w.1 origin*h⁻¹*(w.1 origin)⁻¹)*(w.1 origin*k⁻¹*(w.1 origin)⁻¹)=_
  simp only [seam,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
def atAngle (a:ℝ) (k:SU2):Sample→Sample:=((Lift.rotation (-a)).pull) ∘ (seam k) ∘ (Lift.rotation a).pull
theorem all_angles_preserving (a:ℝ) (k:SU2):MeasurePreserving (atAngle a k) law law:=
  (Lift.rotation (-a)).pull_law.comp ((seam_preserving k).comp (Lift.rotation a).pull_law)
theorem crossing_at_angle (a:ℝ) (k:SU2) (w:Sample) (x y:Phase):
    transport (atAngle a k w) (x.val+a) (y.val+1+a)=
      transport w (x.val+a) (a+1)*k⁻¹*transport w a (y.val+a):=by
  change transport ((Lift.rotation (-a)).pull (seam k ((Lift.rotation a).pull w))) _ _=_
  rw [Lift.pull_transport]
  change transport (seam k ((Lift.rotation a).pull w)) (x.val+a+-a) (y.val+1+a+-a)=_
  rw [add_neg_cancel_right,add_neg_cancel_right,closing_arc,Lift.pull_transport,Lift.pull_transport]
  change transport w (x.val+a) (0+1+a)*k⁻¹*transport w (0+a) (y.val+a)=_
  rw [zero_add,zero_add,add_comm (1:ℝ) a]

#print axioms seam_preserving
#print axioms all_angles_preserving
#print axioms crossing_at_angle
end LQG.Kinematics.Graph.ClosedCircle.Puncture
