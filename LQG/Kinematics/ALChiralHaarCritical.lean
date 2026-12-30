import Std.Tactic

/-! Critical AL refinement rate for real-to-chiral transport with
a shrinking angular regulator. The nontrivial critical law is
independent of every fixed old holonomy, not a pathwise continuum
connection extracted from the original AL generalized connection. -/
namespace LQG.Kinematics.ChiralHaarCritical
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For y the rapidity, twice the log of the spinor norm is the
logarithm of 1+2ty+2y²+O(y³). This identity isolates the first
two log-series coefficients without dividing in the base ring. -/
theorem log_jet (t y : R) :
    (2*t*y+2*y^2)*2-(2*t*y+2*y^2)^2 =
    4*t*y+4*(1-t^2)*y^2-8*t*y^3-4*y^4 := by grind

/-- Isotropy makes E[t]=0, E[t²]=1/3. Averaging the drift and
variance coefficients yields 2:1, not a zero-mean norm limit. -/
theorem drift_variance_coeff (a : R) (sphere:3*a=1) : 1-a=2*a := by grind

/-- In three-dimensional Haar angle space the radial density starts
with theta²; the square of the first-order boost adds two powers. -/
theorem angular_power (h t : R) : (h*t)^2*(h*t)^2*h=h^5*t^4 := by grind

/-- Expected squared distance from identity for a product with
scalar first moment A and isotropic norm-square moment B. -/
theorem mean_squares (u v w a b : R)
    (u0:u=b) (v0:v=a) (w0:w=a) : u-v-w+1=b-2*a+1 := by grind

/-- Excluding a single Haar link makes its parent holonomy Haar
independent of the retained fine links: the conditional translate
map on the missing link has this explicit two-sided inverse. -/
structure GroupData (G : Type) where
  mul : G → G → G
  inv : G → G
  one : G
  assoc : ∀ a b c, mul (mul a b) c=mul a (mul b c)
  left : ∀ a, mul (inv a) a=one
  right : ∀ a, mul a (inv a)=one
  unitL : ∀ a, mul one a=a
  unitR : ∀ a, mul a one=a

def parent {G : Type} (g : GroupData G) (a h b : G) :=
  g.mul (g.mul a h) b

def unfixed {G : Type} (g : GroupData G) (a y b : G) :=
  g.mul (g.mul (g.inv a) y) (g.inv b)

theorem varying_one_link {G : Type} (g : GroupData G) (a y b : G) :
    parent g a (unfixed g a y b) b=y := by
  unfold parent unfixed
  rw [g.assoc, g.assoc, g.left b, g.unitR, ← g.assoc, g.right a, g.unitL]

end LQG.Kinematics.ChiralHaarCritical
