import LQG.Continuum.RectangleStokes
/-! Quantitative non-Abelian rectangular Stokes. In the defining SU(2)
operator norm an area-w rectangle incurs at most the sum of the actual
plaquette errors; no independence and no gauge fixing is needed. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
theorem error_left (a u v:SU2):opdist (a*u) (a*v)=opdist u v:=by
  change ‖a.val*u.val-a.val*v.val‖=‖u.val-v.val‖
  rw [←mul_sub,CStarRing.norm_mem_unitary_mul _ (Matrix.mem_specialUnitaryGroup_iff.mp a.2).1]
theorem error_right (u v a:SU2):opdist (u*a) (v*a)=opdist u v:=by
  change ‖u.val*a.val-v.val*a.val‖=‖u.val-v.val‖
  rw [←sub_mul,CStarRing.norm_mul_mem_unitary _ (Matrix.mem_specialUnitaryGroup_iff.mp a.2).1]
theorem error_tri (a b c:SU2):opdist a c≤opdist a b+opdist b c:=by
  change ‖a.val-c.val‖ ≤ ‖a.val-b.val‖+‖b.val-c.val‖
  calc _=‖(a.val-b.val)+(b.val-c.val)‖:=by rw [sub_add_sub_cancel]
       _≤_:=norm_add_le _ _
private theorem move (k:F) (a b:SU2):a*(phase k*b)=phase k*(a*b):=by rw [←mul_assoc,←phase_comm,mul_assoc]

theorem row_error {P Q X Y e f Z:SU2} {a b:F}:
    opdist ((P*e)*Z) (phase (a+b)*(Y*(Q*f))) ≤
      opdist (e*Z) (phase b*(X*f))+opdist (P*X) (phase a*(Y*Q)):=by
  let bridge:=P*(phase b*(X*f))
  have first:opdist ((P*e)*Z) bridge=opdist (e*Z) (phase b*(X*f)):=by
    rw [mul_assoc P e Z];exact error_left P _ _
  have second:opdist bridge (phase (a+b)*(Y*(Q*f)))=opdist (P*X) (phase a*(Y*Q)):=by
    have h1:bridge=phase b*((P*X)*f):=by unfold bridge;rw [move b P (X*f),mul_assoc P X f]
    have h2:phase (a+b)*(Y*(Q*f))=phase b*((phase a*(Y*Q))*f):=by
      rw [add_comm a b,phase_add];simp only [mul_assoc]
    rw [h1,h2,error_left (phase b) ((P*X)*f) ((phase a*(Y*Q))*f),error_right (P*X) (phase a*(Y*Q)) f]
  exact (error_tri _ bridge _).trans_eq (congrArg₂ (·+·) first second)

theorem column_error {P Q R S X Y Z:SU2} {a b:F}:
    opdist (P*(R*Z)) (phase (a+b)*((S*Y)*X)) ≤
      opdist (P*R) (phase a*(S*Q))+opdist (Q*Z) (phase b*(Y*X)):=by
  let bridge:=(phase a*(S*Q))*Z
  have first:opdist (P*(R*Z)) bridge=opdist (P*R) (phase a*(S*Q)):=by
    rw [←mul_assoc P R Z];exact error_right _ _ Z
  have second:opdist bridge (phase (a+b)*((S*Y)*X))=opdist (Q*Z) (phase b*(Y*X)):=by
    have h1:bridge=phase a*(S*(Q*Z)):=by unfold bridge;simp only [mul_assoc]
    have h2:phase (a+b)*((S*Y)*X)=phase a*(S*(phase b*(Y*X))):=by
      rw [move b S (Y*X),phase_add];simp only [mul_assoc]
    rw [h1,h2,error_left (phase a) (S*(Q*Z)) (S*(phase b*(Y*X))),error_left S (Q*Z) (phase b*(Y*X))]
  exact (error_tri _ bridge _).trans_eq (congrArg₂ (·+·) first second)

theorem strip_error {H V:ℕ→ℕ→SU2} {b:ℕ→ℕ→F} {r:ℝ}
    (h:∀x y,opdist (H x y*V (x+1) y) (phase (b x y)*(V x y*H x (y+1))) ≤ r) (w y:ℕ):
    opdist (walk (H · y) w*V w y) (phase (rowFlux b w y)*(V 0 y*walk (H · (y+1)) w)) ≤ (w:ℝ)*r:=by
  induction w with
  | zero=>simp [walk,rowFlux,opdist]
  | succ w ih=>
    rw [show rowFlux b (w+1) y=rowFlux b w y+b w y by simp [rowFlux,Finset.sum_range_succ]]
    exact row_error.trans ((add_le_add (h w y) ih).trans_eq (by push_cast;ring))

theorem rectangle_error {H V:ℕ→ℕ→SU2} {b:ℕ→ℕ→F} {r:ℝ}
    (h:∀x y,opdist (H x y*V (x+1) y) (phase (b x y)*(V x y*H x (y+1))) ≤ r) (w n:ℕ):
    opdist (walk (H · 0) w*walk (V w) n) (phase (rectangleFlux b w n)*(walk (V 0) n*walk (H · n) w)) ≤
      (w:ℝ)*(n:ℝ)*r:=by
  induction n with
  | zero=>simp [walk,rectangleFlux,opdist]
  | succ n ih=>
    rw [show rectangleFlux b w (n+1)=rectangleFlux b w n+rowFlux b w n by simp [rectangleFlux,Finset.sum_range_succ]]
    exact column_error.trans ((add_le_add ih (strip_error h w n)).trans_eq (by push_cast;ring))
#print axioms rectangle_error
end LQG.Continuum.Sheet.Twist
