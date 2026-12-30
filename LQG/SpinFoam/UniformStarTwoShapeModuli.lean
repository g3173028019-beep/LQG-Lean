import Std.Tactic

/-! The true 50 squared-edge, 60 fixed-area cap has a two-dimensional
local intrinsic metric family. The Euclidean area and linearized
Heron identities below are independent of the Lorentzian amplitude. -/
namespace LQG.SpinFoam.UniformStarTwoShapeModuli
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Four times the area squared of either matched cap/equator triangle,
with outer ranks displaced by opposite signed axial offsets d. -/
def gram (r l d c:K):K:=
    r^4*(1-c^2)+2*r^2*((l^2/4)*(1-c)+d^2*(1+c))

theorem gram_from_vectors (r l d c:K):
    gram r l d c =
      (r^2+(d+l/2)^2)*(r^2+(-d+l/2)^2)
       - (r^2*c+(d+l/2)*(-d+l/2))^2 := by
  unfold gram
  grind only

theorem endpoints (r l d:K):
    gram r l d 1=(2*r*d)^2 ∧ gram r l d (-1)=(r*l)^2 := by
  constructor <;> unfold gram <;> grind only

theorem chord_difference (r l d x y:K):
    gram r l d x-gram r l d y =
      (y-x)*(r^4*(x+y)+2*r^2*(l^2/4-d^2)) := by
  unfold gram
  grind only

theorem acute_unique (r l d x y:K) (hr:0<r) (hd:d^2<l^2/4)
    (hX:0≤x) (hY:x<y) : gram r l d y<gram r l d x := by
  have rr := OrderedRing.mul_pos hr hr
  have rrrr := OrderedRing.mul_pos rr rr
  have a := OrderedRing.mul_nonneg (Preorder.le_of_lt rrrr)
     (show 0≤x+y by grind)
  have b := OrderedRing.mul_pos rr (show 0<l^2/4-d^2 by grind)
  have pos:0<r^4*(x+y)+2*r^2*(l^2/4-d^2):=by grind only
  have f:=OrderedRing.mul_pos (show 0<y-x by grind) pos
  have h:=chord_difference r l d x y
  grind only

/-- The matched/equator rows share exactly the same chord coefficient
at zero axial offset. Their difference fixes the two radial slots. -/
theorem matched_row_cancel (s D k vx vz wx wz:K) (hD:0<D)
    (h1:(2*s-D)*k+D*(vx+vz)=0)
    (h2:(2*s-D)*k+D*(wx+wz)=0) :
    wx+wz=vx+vz := by
  by_cases h:wx+wz<vx+vz
  · have q:=OrderedRing.mul_lt_mul_of_pos_left h hD; grind only
  · by_cases q:vx+vz<wx+wz
    · have a:=OrderedRing.mul_lt_mul_of_pos_left q hD; grind only
    · grind

/-- Normalize the two nonmatched area rows by the actual nonzero
middle edge squared and eliminate the local matched-row difference. -/
theorem flag_relation (k u vx vz wx wz:K)
    (h1:wx+vx+k*u=0) (h2:wz+vz+k*u=0)
    (h3:wx+wz=vx+vz) :
    vx+vz+k*u=0 := by grind only

/-- One genuine 2-subset has two low endpoints and two high endpoints.
All its four physical chain flags occur. -/
theorem one_middle (u x y p q:K)
    (a:x+p+u=0) (b:x+q+u=0) (c:y+p+u=0) (d:y+q+u=0):
    x=y ∧ p=q := by constructor <;> grind only

/-- Independently solve the relevant real link rows. Middle variables
here are the normalized k*delta L_i^2. The displayed equations are
actual subset chains; no surrogate graph incidence is used. -/
theorem actual_link_rows
    (x1 x2 x4 x8 z7 z11 z13 z14 u3 u5 u6 u9 u10 u12:K)
    (a:x1+z7+u3=0) (b:x2+z7+u3=0) (c:x1+z11+u3=0)
    (d:x1+z7+u5=0) (e:x4+z7+u5=0) (f:x1+z13+u5=0)
    (g:x1+z11+u9=0) (h:x8+z11+u9=0)
    (i:x2+z7+u6=0) (j:x2+z14+u6=0)
    (k:x2+z11+u10=0) (l:x4+z13+u12=0) :
    x2=x1 ∧ x4=x1 ∧ x8=x1 ∧ z11=z7 ∧ z13=z7 ∧ z14=z7 ∧
    u3=-(x1+z7) ∧ u5=u3 ∧ u6=u3 ∧ u9=u3 ∧ u10=u3 ∧ u12=u3 := by
  repeat constructor <;> grind only

/-- The second physical coordinate is reconstructed from the two
distances to the ends of the actual middle axis, not an auxiliary
shape coordinate. -/
theorem offset_readout (r l d:K) :
    (r^2+(d+l/2)^2)-(r^2+(d-l/2)^2)=2*l*d := by grind only

#print axioms gram_from_vectors
#print axioms acute_unique
#print axioms matched_row_cancel
#print axioms actual_link_rows
#print axioms offset_readout
end LQG.SpinFoam.UniformStarTwoShapeModuli
