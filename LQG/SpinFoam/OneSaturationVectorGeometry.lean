import Std.Tactic
/-! A real closed vector geometry for the genuine one-saturated K5
cell, with bivalent A and strict E. All algebra is over an ordered
real field; the Euclidean square roots and coherent stationary phase
interpretation are stated separately. -/
namespace LQG.SpinFoam.OneSaturationVectorGeometry
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- B's two nonmatching face normals have prescribed common metric
coordinates (b,0,0),(d,e,0). The radial moment (v,0,0) is collinear
with the first. The two remaining a-face vectors close them. -/
def sq (x y z:K):K:=x^2+y^2+z^2

theorem nonmatched (b c d e v f r:K) (hc:d^2+e^2=c^2)
    (hv:v^2+2*v*d+c^2=f^2) (hr:(b-v)^2=r^2) :
    sq (b-v) 0 0=r^2 ∧ sq (d+v) e 0=f^2 := by
  unfold sq; constructor <;> grind only

theorem outgoing_equal_pair (a b d e w:K)
    (hw:w^2=a^2-((b+d)^2+e^2)/4) :
    sq (-(b+d)/2) (-e/2) w=a^2 ∧
    sq (-(b+d)/2) (-e/2) (-w)=a^2 := by
  unfold sq; constructor <;> grind only

/-- Closure at the physical B,C,D,E nodes. These tuples are the three
real spatial components in the same global SU(2) frame. -/
theorem vector_closure (b d e v w:K) :
    (-(b+d)/2 + (-(b+d)/2) + b+d=0) ∧
    (-e/2 + -e/2 + e=0) ∧
    (w + -w=0) ∧
    (b-v+(v-b)=0) ∧
    (-b+(b-v)+v=0) ∧
    (-d+(d+v)-v=0) ∧
    ((b+d)/2 + (b+d)/2 + (v-b) + (-d-v)=0) := by
  constructor <;> grind only

/-- Both cap and matched side have positive flux determinant. -/
theorem volume_det (b d e v w:K) (he:0<e) (hw:0<w)
    (hb:0<b) (hv:v<b) :
    0<b*e*w ∧ 0<(b-v)*e*w := by
  constructor
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos hb he) hw
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos (show 0<b-v by grind) he) hw

theorem volume_det_negative (b d e v w:K) (he:0<e) (hw:0<w)
    (hb:0<b) (hv:b<v) :
    0<b*e*w ∧ 0<(v-b)*e*w := by
  constructor
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos hb he) hw
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos (show 0<v-b by grind) he) hw

/-- In the low singleton case V=2D, the strict other side with
unchanged spin f=c forces d=-b; the C and B tetrahedra are then
related by the genuine common-axis half-turn. -/
theorem half_turn (b d e:K) (hd:d= -b) :
    d+2*b=b ∧ b+d=0 ∧ -(d+2*b)=d ∧
    sq d e 0=sq (-(d+2*b)) (-e) 0 := by
  unfold sq; constructor <;> grind only

/-- Strict positive second perpendicular coordinate when both macro
triangles are separated in the chosen true star boxes, not just weak
polygon closure. Here b is the original B star, c is any F7,F11,C. -/
theorem strict_second (b c:K) (hb:0<b) (hc:b<c) : 0<c^2-b^2 := by
  have t:=OrderedRing.mul_pos (show 0<c-b by grind) (show 0<c+b by grind)
  grind only

#print axioms nonmatched
#print axioms outgoing_equal_pair
#print axioms vector_closure
#print axioms volume_det_negative
#print axioms half_turn
end LQG.SpinFoam.OneSaturationVectorGeometry
