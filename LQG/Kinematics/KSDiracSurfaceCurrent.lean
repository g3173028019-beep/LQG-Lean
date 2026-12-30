import LQG.Kinematics.KSSurfaceNull
import LQG.Kinematics.WilsonPetalOrientation

/-! Pointwise checks after Cartan elimination in Holst–Dirac, not
a torsion-free substitution in the kinematical connection. -/
namespace LQG.Kinematics.KS.DiracSurfaceCurrent
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.KS.SurfaceNull
variable {R : Type} [CommRing R]

private theorem vext (a b : V R) (h₁ : a.x=b.x) (h₂ : a.y=b.y)
    (h₃ : a.z=b.z) : a=b := by
  rcases a with ⟨_,_,_⟩; rcases b with ⟨_,_,_⟩
  dsimp at *; grind

/-- Triple product valid without choosing an axial or triad direction. -/
theorem cartan_action (X current n : V R) :
    (X.cross current).cross n =
     (V.scale (X.dot n) current).plus (V.scale (-(current.dot n)) X) := by
  apply vext <;> dsimp [V.cross,V.scale,V.plus,V.dot] <;> grind

def ex : V R := ⟨1,0,0⟩
def ey : V R := ⟨0,1,0⟩
def ez : V R := ⟨0,0,1⟩
/-- Direct local Gauss check: a torsion-free spin connection plus
the induced matter contorsion carries the missing gravitational flux. -/
theorem gauss_source (current : V R) :
    (((ex.cross current).cross ex).plus ((ey.cross current).cross ey)).plus
          ((ez.cross current).cross ez)=V.scale 2 current := by
  apply vext <;> dsimp [ex,ey,ez,V.cross,V.scale,V.plus] <;> grind

/-- W in the canonical half-density convention; z = J_axial · n. -/
def wh (s t u a b e gamma g z : R) : Mat R :=
  let v := w s t u a b e gamma
  ⟨v.a-g*z,v.b,v.c,v.d-g*z⟩
/-- Returning to the pre-half-density variable adds h times the
oriented quarter turn to W, where h=(gamma*kappa/(4*alpha))*J⁰. -/
def wr (v : Mat R) (h : R) : Mat R := ⟨v.a,v.b-h,v.c+h,v.d⟩
theorem canonical_traces (s t u a b e gamma g z : R) :
    tr (wh s t u a b e gamma g z)+2*g*z=s+u ∧
    tr (jLeft (wh s t u a b e gamma g z))=gamma*(a+e) := by
  constructor <;> dsimp [wh,w,tr,jLeft] <;> grind
theorem raw_traces (s t u a b e gamma g z h : R) :
    tr (wr (wh s t u a b e gamma g z) h)+2*g*z=s+u ∧
    tr (jLeft (wr (wh s t u a b e gamma g z) h))+2*h=gamma*(a+e) := by
  constructor <;> dsimp [wr,wh,w,tr,jLeft] <;> grind
theorem null_product (s t u a b e gamma g z : R) :
    (tr (jLeft (wh s t u a b e gamma g z)))^2
     -gamma^2*(tr (wh s t u a b e gamma g z)+2*g*z)^2
    = gamma^2*((a+e)+(s+u))*((a+e)-(s+u)) := by
  dsimp [wh,w,tr,jLeft]; grind

/-- Round sphere: six times the mass bias after angular integration
(<cos theta>=0 and <cos² theta>=1/3), clearing the 1/r. -/
theorem sphere_bias (r k z : R) :
    3*r*(4*(r*k)^2-4)-4*r*(r*z)^2
       -3*r*(4*(r*k)^2-4) = -4*z^2*r^3 := by grind

/-- The spurious outward expansion at the actual contracting marginal
sphere; hr encodes r H = -1, z = g*(J · n). -/
theorem marginal (r H z : R) (hr:r*H= -1) :
    2*r*H+2-2*r*z= -2*r*z := by grind
end LQG.Kinematics.KS.DiracSurfaceCurrent
