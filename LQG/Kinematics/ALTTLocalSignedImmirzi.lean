import LQG.Kinematics.ALTrueTTLoopSurface

/-! Local signed-Immirzi readout in the free graviton representation.
The polynomial fourth-order symbol provides true compact TT test tensors:
no nonlocal transverse projection of a spatial cutoff is required.
The commuting quadrature and its two signed contrasts use the actual
torsion-free connection/triad covariance. -/
namespace LQG.Kinematics.TTLocalImmirzi
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TTLoopSurface
variable {R : Type} [CommRing R]

/-- Symbol Q=(k.k) I-k tensor k, with no denominator. -/
def trans (k u : V R) : V R :=
  (V.scale (k.dot k) u).plus (V.scale (-(k.dot u)) k)

/-- Twice the fourth-order TT filter applied to v tensor v, acting on p. -/
def tensor (k v p : V R) : V R :=
  (V.scale (2*(trans k v).dot p) (trans k v)).plus
    (V.scale (-(v.dot (trans k v))) (trans k p))

theorem symbol_orthogonal (k v : V R) : (trans k v).dot k=0 := by
  dsimp [trans,V.plus,V.scale,V.dot]; grind

theorem symbol_square (k v : V R) :
    (trans k v).dot (trans k v)=(k.dot k)*(v.dot (trans k v)) := by
  dsimp [trans,V.plus,V.scale,V.dot]; grind

theorem tensor_transverse (k v : V R) : tensor k v k=V.zero := by
  dsimp [tensor,trans,V.plus,V.scale,V.dot,V.zero]
  apply V.ext <;> dsimp <;> grind

theorem tensor_tracefree (k v : V R) :
    (tensor k v ex).x+(tensor k v ey).y+(tensor k v ez).z=0 := by
  dsimp [tensor,trans,ex,ey,ez,V.plus,V.scale,V.dot]; grind

theorem local_filter_nonzero :
    (tensor (ez : V R) ex ex).x=1 ∧ (tensor (ez : V R) ex ey).y= -1 := by
  dsimp [tensor,trans,ex,ey,ez,V.plus,V.scale,V.dot]; constructor <;> grind

/-- Metric momentum coefficient is g and the metric-amplitude coefficient
is sigma times 1-s/g in the scaled real oscillator. -/
def sample (helicity g inv s q p : R) : R :=
  (helicity*q+g*p) + s*(-inv*(helicity*q))
def power (g inv s : R) : R := g^2+(1-s*inv)^2

theorem true_quadrature (h g i s q p : R) :
    sample h g i s q p=h*(1-s*i)*q+g*p := by dsimp [sample]; grind

theorem gaussian_power (h g i s : R) (unit : h^2=1) :
    (h*(1-s*i))^2+g^2=power g i s := by dsimp [power]; grind

/-- Reversing the contrast reverses only the curl/triad contribution.
At equal s the whole family's symplectic form is zero. -/
theorem quadrature_bracket (h g i s t : R) (recip : g*i=1) :
    (h*(1-s*i))*g-g*(h*(1-t*i))=h*(t-s) := by grind

theorem reciprocal_contrast (g i s : R) :
    power g i s-power g i (-s) = -4*s*i := by dsimp [power]; grind

theorem signed_parameter_unique (g j i h s u : R) (gi : g*i=1) (jh : j*h=1)
    (su : (4*s)*u=1) (plus : power g i s=power j h s)
    (minus : power g i (-s)=power j h (-s)) : g=j := by
  have e := reciprocal_contrast g i s
  have f := reciprocal_contrast j h s
  have eq : (4*s)*i=(4*s)*h := by grind
  have ih : i=h := by
    calc i = u*((4*s)*i) := by grind
         _ = u*((4*s)*h) := by rw [eq]
         _ = h := by grind
  calc g = g*(j*h) := by grind
       _ = j*(g*i) := by rw [ih]; grind
       _ = j := by grind

#print axioms tensor_transverse
#print axioms tensor_tracefree
#print axioms local_filter_nonzero
#print axioms gaussian_power
#print axioms quadrature_bracket
#print axioms signed_parameter_unique
end LQG.Kinematics.TTLocalImmirzi
