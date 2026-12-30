import LQG.Kinematics.MeridianTensorWilsonTomography
/-! The fundamental, vector and rank-two traceless probes are complete for
ALL signed-rotation averages of functions of this four-link trace. This
is not completeness for all Wilson words on the graph: three independent
based loops remain before diffeomorphism averaging. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [Field R]
private theorem cancel {u x y:R} (nz:u≠0) (e:u*x=u*y):x=y:=by
  have i:=Field.mul_inv_cancel nz;have h:=congrArg (fun v:R=>v*u⁻¹) e;grind
private theorem four_cancel {x y:R} (two:(2:R)≠0) (h:4*x=4*y):x=y:=by
  apply cancel two;apply cancel two;grind
private theorem sum_pair (two:(2:R)≠0) (P a b:R) (f:R→R)
    (square:(2*a-P)*(2*a-P)=(2*b-P)*(2*b-P)):
    f a+f (P-a)=f b+f (P-b):=by
  by_cases e:a=b
  · rw [e]
  have diff:4*(a-b)*(a+b-P)=0:=by grind
  have h0:(a-b)*(a+b-P)=0:=four_cancel two (by grind)
  have h1:a+b-P=0:=cancel (u:=a-b) (fun z=>e (by grind)) (by grind)
  have flip:P-a=b:=by grind
  have flip':P-b=a:=by grind
  rw [flip,flip'];grind

theorem complete_for_scalar_probes (two:(2:R)≠0) {A B:Bank R}
    (half:properSum connectedState A=properSum connectedState B)
    (one:properSum Sone A=properSum Sone B) (twoSpin:properSum Stwo A=properSum Stwo B)
    (f:R→R):
    properSum (fun C=>f (connectedState C)) A=properSum (fun C=>f (connectedState C)) B:=by
  rw [proper_projection,proper_projection] at half
  have p:productState A=productState B:=four_cancel two half
  have pair {e d:Bool} (h:axisSquare A e=axisSquare B d):
      f (basedMix A e)+f (productState A-basedMix A e)=
      f (basedMix B d)+f (productState B-basedMix B d):=by
    dsimp [axisSquare] at h;rw [p] at h ⊢
    exact sum_pair two _ _ _ f h
  rw [proper_four,proper_four]
  rcases recover_poles two p one twoSpin with ⟨ss,nn⟩ | ⟨sn,ns⟩
  · have s:=pair ss;have n:=pair nn;unfold orbitFour;grind
  · have s:=pair sn;have n:=pair ns;unfold orbitFour;grind

theorem tomography_iff (two:(2:R)≠0) {A B:Bank R}:
    (properSum connectedState A=properSum connectedState B ∧
     properSum Sone A=properSum Sone B ∧ properSum Stwo A=properSum Stwo B) ↔
    ∀f:R→R,properSum (fun C=>f (connectedState C)) A=properSum (fun C=>f (connectedState C)) B:=by
  constructor
  · rintro ⟨h,i,j⟩;exact complete_for_scalar_probes two h i j
  · intro all
    have h1:Sone (R:=R)=(fun C=>connectedState C*connectedState C-1):=by
      funext C;exact TensorSpin.spin_one _ (loop C false*loop C true).property
    have h2:Stwo (R:=R)=(fun C=>let z:=connectedState C;(z*z)*(z*z)-3*(z*z)+1):=by
      funext C;exact TensorSpin.spin_two _ (loop C false*loop C true).property
    exact ⟨all id,h1 ▸ all (fun z=>z*z-1),h2 ▸ all (fun z=>(z*z)*(z*z)-3*(z*z)+1)⟩
#print axioms complete_for_scalar_probes
#print axioms tomography_iff
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
