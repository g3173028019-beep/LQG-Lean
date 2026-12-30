import LQG.Canonical.ChangingSpinWallWindow
/-! The wall deformation does not merely bound the spin-one scalar Green
function. It transports the part of its dissipative response originating
from all vertices away from the root, with an exact factor. This is
distinct from claiming a unitary equivalence of the two Hamiltonians. -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std ConeHP
variable {R:Type} [Field R]
/-- t=x+iy, input m=a−il. Output k=e−ih. D=16−15tm. -/
def dre(x y a l:R):R:=16-15*(x*a+y*l)
def dim(x y a l:R):R:=15*(x*l-y*a)
def modD(x y a l:R):R:=dre x y a l^2+dim x y a l^2

theorem output_square (x y a l e h:R)
    (r:dre x y a l*e+dim x y a l*h=a)
    (i:dre x y a l*h-dim x y a l*e=l):
    modD x y a l*(e^2+h^2)=a^2+l^2:=by
  calc
    _=(dre x y a l*e+dim x y a l*h)^2+(dre x y a l*h-dim x y a l*e)^2:=by
      dsimp only [modD];grind
    _=_:=by rw [r,i]

theorem output_loss (x y a l e h:R)
    (r:dre x y a l*e+dim x y a l*h=a)
    (i:dre x y a l*h-dim x y a l*e=l):
    modD x y a l*h=16*l-15*y*(a^2+l^2):=by
  calc
    _=dre x y a l*(dre x y a l*h-dim x y a l*e)+
      dim x y a l*(dre x y a l*e+dim x y a l*h):=by dsimp only [modD];grind
    _=_:=by rw [r,i];unfold dre dim;grind

/-- The exact off-root Ward mass. For a self-adjoint true resolvent,
loss−y|m|²=y Σ_{w≠∅}|column(w)|². No spectral or positivity assumption
is needed for the algebraic identity itself. -/
theorem off_root_transport (x y a l e h:R)
    (r:dre x y a l*e+dim x y a l*h=a)
    (i:dre x y a l*h-dim x y a l*e=l):
    modD x y a l*(h-y*(e^2+h^2))=16*(l-y*(a^2+l^2)):=by
  have s:=output_square x y a l e h r i
  have d:=output_loss x y a l e h r i
  calc
    _=modD x y a l*h-y*(modD x y a l*(e^2+h^2)):=by grind
    _=_:=by rw [s,d];grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Two-sided regulator-positive comparison. Since the bare response is
strictly positive, so is the wall response, including when the real part
of the wall denominator happens to vanish. -/
theorem loss_compare (x y a l e h:R)(ypos:0≤y)(ward:y*(a^2+l^2)≤l)
    (r:dre x y a l*e+dim x y a l*h=a)
    (i:dre x y a l*h-dim x y a l*e=l):
    l ≤ modD x y a l*h ∧ modD x y a l*h ≤ 16*l:=by
  have ar:0≤a^2:=OrderedRing.sq_nonneg
  have lr:0≤l^2:=OrderedRing.sq_nonneg
  have pos:0≤a^2+l^2:=by grind
  have p:=OrderedRing.mul_nonneg ypos pos
  rw [output_loss x y a l e h r i]
  constructor <;>grind

/-- At a real energy, the Poisson-regulator subtraction vanishes without
requiring finite derivatives of either boundary Green function. -/
theorem real_response (x a l e h:R)
    (r:dre x 0 a l*e+dim x 0 a l*h=a)
    (i:dre x 0 a l*h-dim x 0 a l*e=l):
    modD x 0 a l*h=16*l:=by have d:=output_loss x 0 a l e h r i;grind
#print axioms off_root_transport
#print axioms loss_compare
#print axioms real_response
end LQG.Canonical.WallTransfer
