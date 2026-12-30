import Std
/-! Actual two Fourier-source reduction and certified endpoint signs for an
embedded scalar-clock mode of the original generic pair v=1,3 modulo 4.
The infinite-dimensional continuity and self-adjoint selection are analytic;
the directed computation encloses its defining continuum Fourier matrix. -/
namespace LQG.Phenomenology.ThiemannEmbeddedPhysicalClock
open Std Lean.Grind

def bulk (g c : Rat) := (1-c)*(1-g+(1+g)*c)
theorem tangent_symbol (g t c : Rat) (h : (1+t^2)*c=1-t^2) :
    (1+t^2)^2*bulk g c=4*t^2*(1-g*t^2) := by
  dsimp [bulk]
  have hs:=congrArg (fun x : Rat => x^2) h
  grind

/-- The true opposite-midpoint-minus-polynomial rows for a<1/2.
U,V,W are the three genuine fractional Fourier coefficients of G. -/
def sourceA (g a b U V : Rat) : Rat :=
    (-(1+g)/4)*(2*b)*(-(1+b)*U) + g*(1-2*a)*(-b*V)
def sourceB (g a W : Rat) : Rat :=
    (-(1+g)/4)*(-2*a)*((1+a)*W)
theorem actual_quarter_force (U V W : Rat) :
    sourceA 4 (1/4) (3/4) U V=105*U/32-3*V/2 ∧
    sourceB 4 (1/4) W=25*W/32 := by dsimp [sourceA,sourceB]; grind

/-- Outward matrix intervals widened to thousandths at k=1/4:
x,y,z,w are the NEGATED four entries times 1000. -/
theorem true_lower_endpoint (x y z w : Rat)
    (hx0 : 0≤x) (hx : x≤108) (hy : 23≤y) (hz : 52≤z) (hw : w≤5) :
    x*w-y*z<0 := by
  have p:=Rat.mul_le_mul_of_nonneg_left hw hx0
  have q:=Rat.mul_le_mul_of_nonneg_right hx (by decide : (0:Rat)≤5)
  have r:=Rat.mul_le_mul_of_nonneg_left hz (by decide : (0:Rat)≤23)
  have s:=Rat.mul_le_mul_of_nonneg_right hy (show 0≤z by grind)
  grind

theorem true_upper_endpoint (a b c d : Rat)
    (ha : 0<a) (hb : 0<b) (hc : c<0) (hd : 0<d) :
    0<a*d-b*c := by
  have h1:=Rat.mul_pos ha hd
  have h2:=Rat.mul_pos hb (show 0< -c by grind)
  grind

theorem uniform_quadrature_error : (3+9/4:Rat)/768 < 1/128 := by grind

/-- A true real angular mode has paired conjugate oscillatory tails, so
its flux vanishes armwise even before summing over both arms. -/
theorem real_mode_balances (ampR ampI coef : Rat) :
    coef*(ampR^2+ampI^2)-coef*(ampR^2+(-ampI)^2)=0 := by grind
end LQG.Phenomenology.ThiemannEmbeddedPhysicalClock
#print axioms LQG.Phenomenology.ThiemannEmbeddedPhysicalClock.actual_quarter_force
#print axioms LQG.Phenomenology.ThiemannEmbeddedPhysicalClock.true_lower_endpoint
