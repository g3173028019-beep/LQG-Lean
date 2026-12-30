import Std
namespace LQG.Canonical.QRLGWeyl
open Lean.Grind Std
variable {R:Type}[Field R]
/-- Plane-wave conjugates of the one-step integer-j translation stencils. -/
def even(z zi:R)(f:Int→R)(n:Int):R:=z*f (n+1)+zi*f (n-1)-2*f n
def odd(z zi:R)(f:Int→R)(n:Int):R:=z*f (n+1)-zi*f (n-1)
def er(z zi:R)(f:Int→R)(n:Int):R:=even z zi f n-(z+zi-2)*f n
def eo(z zi:R)(f:Int→R)(n:Int):R:=odd z zi f n-(z-zi)*f n
/-- The first derivative costs sin θ, not 1; essential for an unscaled Weyl sequence. -/
theorem even_error(z zi:R)(f:Int→R)(n:Int):2*er z zi f n=(z+zi)*(f (n+1)+f (n-1)-2*f n)+(z-zi)*(f (n+1)-f (n-1)):=by unfold er even;grind
/-- Actual fourth stencil; no absolute-value bound losing the quadratic cancellation. -/
theorem quartic(z zi:R)(unit:z*zi=1)(f:Int→R)(n:Int):even z zi (even z zi f) n=z^2*f (n+2)-4*z*f (n+1)+6*f n-4*zi*f (n-1)+zi^2*f (n-2):=by
 unfold even
 have u:=congrArg (fun t:R=>t*f n) unit
 grind
theorem lor_error(z zi:R)(f:Int→R)(n:Int):even z zi (even z zi f) n-(z+zi-2)^2*f n=even z zi (er z zi f) n+(z+zi-2)*er z zi f n:=by unfold er even;grind
theorem odd_error(z zi:R)(f:Int→R)(n:Int):eo z zi f n=z*(f (n+1)-f n)+zi*(f n-f (n-1)):=by unfold eo odd;grind
/-- Distinct active axes: both single-axis errors enter with the *small* other phase. -/
theorem eucl_error(z zi w wi:R)(f g:Int→R)(n m:Int):odd z zi f n*odd w wi g m-(z-zi)*(w-wi)*f n*g m=(z-zi)*f n*eo w wi g m+(w-wi)*g m*eo z zi f n+eo z zi f n*eo w wi g m:=by unfold eo;grind
def energy(a b c:R):R:= -(a*b+a*c+b*c)
theorem covers(k:R):energy k k 0= -k^2 ∧ energy k (-k) 0=k^2 ∧ energy (0:R) 0 0=0:=by unfold energy;constructor;grind;constructor <;>grind
#print axioms even_error
#print axioms quartic
#print axioms eucl_error
end LQG.Canonical.QRLGWeyl
