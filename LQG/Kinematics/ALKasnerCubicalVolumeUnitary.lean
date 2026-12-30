import LQG.Kinematics.ALTTKasnerStapleWilson

/-! Exact finite algebra of the six-valent AL volume and the
volume-pulsed cubic Kasner Wilson loop. The separate note derives
semiclassical propagation for the actual graph AL unitary. -/
namespace LQG.Kinematics.KasnerCubicalVolumeUnitary
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson

variable {R : Type} [CommRing R]

def diff (a b : V R) : V R := plus a (scale (-1) b)
def det3 (a b c : V R) := dot (cross a b) c
theorem det_diff_a (a b c d : V R) :
    det3 (diff a b) c d=det3 a c d-det3 b c d := by
  simp only [det3,diff,plus,scale,cross,dot]
  grind
theorem det_diff_b (a b c d : V R) :
    det3 a (diff b c) d=det3 a b d-det3 a c d := by
  simp only [det3,diff,plus,scale,cross,dot]
  grind
theorem det_diff_c (a b c d : V R) :
    det3 a b (diff c d)=det3 a b c-det3 a b d := by
  simp only [det3,diff,plus,scale,cross,dot]
  grind

/-- The six permutations of each oriented independent triple give
factor six in the ordered AL sum. Its remaining signed eight terms
are exactly this unscaled determinant; division by eight gives Q. -/
theorem six_germ_symbol (xp xm yp ym zp zm : V R) :
    det3 (diff xp xm) (diff yp ym) (diff zp zm) =
      det3 xp yp zp-det3 xp yp zm-det3 xp ym zp+det3 xp ym zm
      -det3 xm yp zp+det3 xm yp zm+det3 xm ym zp-det3 xm ym zm := by
  simp only [det_diff_a,det_diff_b,det_diff_c]
  grind

def axisX (c s : R) : Q R := ⟨c,⟨s,0,0⟩⟩
def axisY (c s : R) : Q R := ⟨c,⟨0,s,0⟩⟩
/-- Endpoint coadjoint transport of the actual link-aligned flux. -/
theorem axial_transport (c s a : R) :
    moved (axisX c s) (axisX 0 a)=axisX 0 ((c^2+s^2)*a) := by
  simp only [axisX,moved,mul,cj,dot,plus,cross,scale,Q.mk.injEq,V.mk.injEq]
  repeat' constructor <;> grind
theorem normalized_axial_transport (c s a : R) (h:c^2+s^2=1) :
    moved (axisX c s) (axisX 0 a)=axisX 0 a := by
  rw [axial_transport,h]
  grind

/-- Scalar quaternion part equals normalized trace. This identity
uses the inverse represented by conjugation on each unit SU(2) link. -/
theorem square_unscaled (c s d t : R) :
    (mul (moved (axisX c s) (axisY d t)) (cj (axisY d t))).s =
      (c^2+s^2)*(d^2+t^2)-2*s^2*t^2 := by
  simp only [axisX,axisY,moved,mul,cj,dot,plus,cross,scale]
  grind
theorem square_trace (c s d t : R) (hx:c^2+s^2=1) (hy:d^2+t^2=1) :
    (mul (moved (axisX c s) (axisY d t)) (cj (axisY d t))).s =
      1-2*s^2*t^2 := by
  rw [square_unscaled,hx,hy]
  grind

/-- Cubical coframes give A_1 A_2 A_3 = V^2.  At fixed oriented
outgoing germ, 4 A_i times the AL-volume gradient is V. -/
theorem coframe_calibration (h a b c : R) :
    (h^2*b*c)*(h^2*c*a)*(h^2*a*b)=(h^3*a*b*c)^2 ∧
    (h^2*b*c)*(h*a)=h^3*a*b*c ∧
    (h^2*c*a)*(h*b)=h^3*a*b*c ∧
    (h^2*a*b)*(h*c)=h^3*a*b*c := by
  repeat' constructor <;> grind

def response (x y z : R) := ((x+z)*(y+z))^2
/-- Signed pair sum x+y from the four pulse strengths. The three
marked coordinate planes then recover each principal curvature. -/
theorem odd_readout (x y z : R) :
    response x y (2*z)-response x y (-(2*z))
    -2*(response x y z-response x y (-z))=24*z^3*(x+y) := by
  simp only [response]
  grind
theorem three_planes (x y z : R) :
    (x+y)+(x+z)-(y+z)=2*x ∧
    (x+y)+(y+z)-(x+z)=2*y ∧
    (x+z)+(y+z)-(x+y)=2*z := by
  repeat' constructor <;> grind

#print axioms six_germ_symbol
#print axioms axial_transport
#print axioms square_trace
#print axioms odd_readout
end LQG.Kinematics.KasnerCubicalVolumeUnitary
