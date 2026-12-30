import LQG.Continuum.TwistRelations
/-! Non-abelian discrete Stokes formula on a rectangular grid whose
elementary SU(2) plaquettes are central. Interior transports truly cancel;
periodic wrapping then encodes the total flux in the commutator of
actual based cycle holonomies. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph
def walk (u:ℕ→SU2):ℕ→SU2
  | 0=>1
  | n+1=>walk u n*u n

private theorem slide (k:F) (a b:SU2):a*(phase k*b)=phase k*(a*b):=by
  rw [←mul_assoc,←phase_comm,mul_assoc]
private theorem append_horizontal {P Q X Y e f Z:SU2} {a b:F}
    (h:P*X=phase a*(Y*Q)) (k:e*Z=phase b*(X*f)):
    (P*e)*Z=phase (a+b)*(Y*(Q*f)):=by
  rw [mul_assoc P e Z,k,slide,←mul_assoc P X f,h,mul_assoc (phase a),←mul_assoc (phase b) (phase a),
    ←phase_add,add_comm b a,mul_assoc Y Q f]
private theorem append_vertical {P Q R S X Y Z:SU2} {a b:F}
    (h:P*R=phase a*(S*Q)) (k:Q*Z=phase b*(Y*X)):
    P*(R*Z)=phase (a+b)*((S*Y)*X):=by
  rw [←mul_assoc P R Z,h,mul_assoc (phase a),mul_assoc S Q Z,k,slide,←mul_assoc (phase a) (phase b),
    ←phase_add,mul_assoc S Y X]

def rowFlux (b:ℕ→ℕ→F) (w y:ℕ):F:=∑x∈Finset.range w,b x y
def rectangleFlux (b:ℕ→ℕ→F) (w h:ℕ):F:=∑y∈Finset.range h,rowFlux b w y
theorem strip {H V:ℕ→ℕ→SU2} {b:ℕ→ℕ→F}
    (h:∀x y,H x y*V (x+1) y=phase (b x y)*(V x y*H x (y+1))) (w y:ℕ):
    walk (H · y) w*V w y=phase (rowFlux b w y)*(V 0 y*walk (H · (y+1)) w):=by
  induction w with
  | zero=>simp [walk,rowFlux]
  | succ w ih=>
    rw [show rowFlux b (w+1) y=rowFlux b w y+b w y by simp [rowFlux,Finset.sum_range_succ]]
    exact append_horizontal ih (h w y)

theorem stokes_rectangle {H V:ℕ→ℕ→SU2} {b:ℕ→ℕ→F}
    (h:∀x y,H x y*V (x+1) y=phase (b x y)*(V x y*H x (y+1))) (w n:ℕ):
    walk (H · 0) w*walk (V w) n=phase (rectangleFlux b w n)*(walk (V 0) n*walk (H · n) w):=by
  induction n with
  | zero=>simp [walk,rectangleFlux]
  | succ n ih=>
    rw [show rectangleFlux b w (n+1)=rectangleFlux b w n+rowFlux b w n by simp [rectangleFlux,Finset.sum_range_succ]]
    exact append_vertical ih (strip h w n)

theorem periodic_rectangle {H V:ℕ→ℕ→SU2} {b:ℕ→ℕ→F}
    (h:∀x y,H x y*V (x+1) y=phase (b x y)*(V x y*H x (y+1))) (w n:ℕ)
    (hH:∀x,H x n=H x 0) (hV:V w=V 0):
    Rel (rectangleFlux b w n) (walk (H · 0) w) (walk (V 0) n):=by
  have he:=stokes_rectangle h w n
  rwa [hV,funext hH] at he
#print axioms stokes_rectangle
#print axioms periodic_rectangle
end LQG.Continuum.Sheet.Twist
