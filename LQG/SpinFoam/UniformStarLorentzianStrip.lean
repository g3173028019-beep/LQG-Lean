import Std.Tactic

/-! The original 24-cell Lorentzian strip admits a genuine length metric
with all five tetrahedral facets spacelike, both uniform regular caps,
and two exactly selectable integral radial area labels. This leaf
checks its local squared-distance, Gram and area-Jacobian algebra. -/
namespace LQG.SpinFoam.UniformStarLorentzianStrip
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Cross-multiplied comparison of the cap's triangle-plane altitude
with its nonmatched edge altitude. Here x and r are squared radii. -/
theorem altitude_gap (u x r:K) (hu:0<u) (hxr:x<r):
    u*x*(r+u/4)<u*r*(x+u/4) := by
  have pp:=OrderedRing.mul_pos hu (show 0<r-x by grind)
  have p:=OrderedRing.mul_pos hu pp
  grind

theorem all_side_margin (h d s t:K)
    (h1:t=s-h) (h2:s<h+d) : 0<d-t := by grind only

/-- Original radial triangle, with squared P-Q length 4s, equal
squared P-v and Q-v lengths v. The right side is its area squared. -/
theorem radial_heron (s v:K) :
    (2*(4*s*v+4*s*v+v*v)-((4*s)^2+v^2+v^2))/16
      = s*(v-s) := by grind only

/-- Invariant oriented 4-volume determinant of the actual Lorentzian
coordinates: twice the planar triangle area and the P,Q time-normal
two-by-two determinant. -/
theorem four_gram_determinant (a time normal:K):
    -((2*a)*(2*time*normal))^2= -16*a^2*time^2*normal^2 := by
  grind only

/-- The rescaled determinant of the exact two radial square-area
derivatives, in coordinates u=L^2, s=|P-Q|^2/4. Scaling the second
row by 4*u^2 clears its nonzero denominators. -/
theorem radial_jacobian (u s b:K):
    s*(16*b^2*u+u^3-8*s*u^2)-
      (u-2*s)*s*(u^2-16*b^2)
       = 2*s*(16*b^2*(u-s)-3*s*u^2) := by grind only

/-- For any actual acute cap, the strict triangle-plane lower height
implies 8*b^2*(u-s)<s*u^2. Hence the area Jacobian cannot vanish. -/
theorem radial_jacobian_negative (u s b:K)
    (hu:0<u) (hs:0<s) (h:8*b^2*(u-s)<s*u^2):
    s*(16*b^2*u+u^3-8*s*u^2)-
      (u-2*s)*s*(u^2-16*b^2)<0 := by
  have uu:=OrderedRing.mul_pos hu hu
  have su:=OrderedRing.mul_pos hs uu
  have neg:16*b^2*(u-s)-3*s*u^2<0 := by grind
  have p:=OrderedRing.mul_pos hs (show 0< -(16*b^2*(u-s)-3*s*u^2) by grind)
  have q:=radial_jacobian u s b
  grind

/-- At an acute root the cap's triangle-plane altitude imposes
the algebraic margin used by the radial Jacobian. Cross multiplied
form uses x=X_e^2, u=L^2, and r=R^2=4b^2/u. -/
theorem acute_margin (u s x r b:K) (hu:0<u) (hs:0<s)
    (hr:u*r=4*b^2) (hx:r<2*x)
    (hl:s*(x+u/4)>u*x) (huS:s<u):
    8*b^2*(u-s)<s*u^2 := by
  have pus:0<u-s:=by grind
  have p:=OrderedRing.mul_lt_mul_of_pos_right hx pus
  have h1:x*(u-s)<s*u/4:=by grind
  have h2:r*(u-s)<s*u/2:=by grind
  have h3:=OrderedRing.mul_lt_mul_of_pos_left h2 hu
  have e1 : u*(r*(u-s))=4*b^2*(u-s) := by grind
  have e2 : u*(s*u/2)=s*u^2/2 := by grind
  rw [e1,e2] at h3
  have h4:=OrderedRing.mul_lt_mul_of_pos_left h3 (show (0:K)<2 by grind)
  grind

/-- The foot of P on the true equator triangle lies on its median.
The singleton and triple barycentrics are equal, strictly positive. -/
theorem foot_weights (x l w:K) (hl:0<l) (hx:l<x)
    (hw:w*(x+l)=l) : 0<w ∧ 0<1-2*w := by
  have xp:0<x+l:=by grind
  have h1:0<w:=by
    by_cases z:0<w
    · exact z
    · have q:=OrderedRing.mul_nonpos_of_nonpos_of_nonneg
          (show w≤0 by grind) (show 0≤x+l by grind)
      grind
  have p:=OrderedRing.mul_pos h1 (show 0<x-l by grind)
  have q:=OrderedRing.mul_pos xp (show 0<(1:K) by grind)
  constructor
  · exact h1
  · by_cases z:0<1-2*w
    · exact z
    · have q' := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
          (show 1-2*w≤0 by grind) (show 0≤x+l by grind)
      grind

#print axioms altitude_gap
#print axioms radial_heron
#print axioms four_gram_determinant
#print axioms radial_jacobian
#print axioms radial_jacobian_negative
#print axioms acute_margin
#print axioms foot_weights
end LQG.SpinFoam.UniformStarLorentzianStrip
