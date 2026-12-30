import LQG.SpinFoam.MatchedThetaLocalMetric

/-! Exact local metric obstruction beside the true paired theta
cap. The neighboring single-extreme tetra has three strict triangle
areas and one zero area. A fixed regular shared triangle makes this
obstruction stable even against arbitrarily long new edges. -/
namespace LQG.SpinFoam.MatchedThetaLocalMetric
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A signed projection parameter along the zero-face base yields
one of the three saturated triangle area relations. -/
theorem collinear_area_saturation (A t X Y : K)
    (hA:0≤A) (hX:0≤X) (hY:0≤Y)
    (hsX:X=t*A ∨ X=-(t*A))
    (hsY:Y=(t-1)*A ∨ Y=-((t-1)*A)) :
    A=X+Y ∨ X=A+Y ∨ Y=A+X := by
  rcases hsX with h | h <;> rcases hsY with k | k
  · right; left
    grind only
  · left
    grind only
  · by_cases hzero:A=0
    · left; grind only
    · have hp:0<A:=by grind
      have hh:0≤t*A := by
        have ht:0≤(t-1)*A := by grind
        grind only
      have hi:t*A≤0 := by grind
      have eq:t*A=0:=by grind
      have h1:(t-1)*A= -A := by grind only
      grind
  · right; right
    grind only

/-- The exact single-extreme areas a,a,b do not admit any
collinear-base tetra when the three polygon inequalities are strict. -/
theorem strict_area_no_zero_face (a b : K) (ha:0<a) (hb:0<b) (hm:b<2*a) :
    ¬(b=a+a ∨ a=b+a ∨ a=b+a) := by
  grind

/-- If replacing a fourth point by its projection onto the fixed
shared edge changes the remaining two face areas by at most e1,e2,
strict triangle margin is bounded by this sum of errors. -/
theorem strict_margin_near_collinear (A U V X Y e1 e2 m : K)
    (hU1:U-X≤e1) (hU2:X-U≤e1)
    (hV1:V-Y≤e2) (hV2:Y-V≤e2)
    (h1:m≤U+V-A) (h2:m≤A+U-V) (h3:m≤A+V-U)
    (hs:A=X+Y ∨ X=A+Y ∨ Y=A+X) :
    m≤e1+e2 := by
  rcases hs with h | h | h <;> grind only

/-- At the original single-extreme physical labels, margin is
exactly the added macro face b when b≤a. -/
theorem single_extreme_margin (a b : K) (ha:0<a) (hb:0<b) (h:b≤a) :
    b≤a+a-b ∧ b≤b+a-a ∧ b≤b+a-a := by
  grind only

/-- Stable bound against softening the zero face. The two
perturbation estimates depend only on fixed edges of the actual
matched triangle; the new fourth point can have arbitrary distance. -/
theorem fixed_triangle_area_floor (b l L1 L2 eps X Y e1 e2 a : K)
    (hb:0<b) (hl:0<l) (ha:0<a) (hba:b≤a)
    (hU1:a-X≤e1) (hU2:X-a≤e1)
    (hV1:a-Y≤e2) (hV2:Y-a≤e2)
    (hE1:l*e1≤eps*L1) (hE2:l*e2≤eps*L2)
    (hs:b=X+Y ∨ X=b+Y ∨ Y=b+X) :
    b*l≤eps*(L1+L2) := by
  have hm:=single_extreme_margin a b ha hb hba
  have m:=strict_margin_near_collinear b a a X Y e1 e2 b
    hU1 hU2 hV1 hV2 hm.1 hm.2.1 hm.2.2 hs
  have p:=OrderedRing.mul_le_mul_of_nonneg_left m (Preorder.le_of_lt hl)
  grind only

/-- Uniform physical scale: if both fixed edge ratio and the
strict macro margin are bounded below, any allowed area for the
previously zero face must itself be macro. -/
theorem macro_zero_face_obstruction
    (b J l L eps alpha beta : K)
    (hJ:0≤J) (ha:0≤alpha) (hb:0≤beta)
    (hL:0<L) (hE:0≤eps) (hmacro:alpha*J≤b)
    (hshape:beta*L≤l) (h: b*l≤eps*L) :
    alpha*beta*J≤eps := by
  have p1:=OrderedRing.mul_nonneg ha hJ
  have p2:=OrderedRing.mul_nonneg hb (Preorder.le_of_lt hL)
  have bp:0≤b:=by grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hmacro p2
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hshape bp
  have e:(alpha*beta*J)*L=alpha*J*(beta*L):=by grind only
  have f:(alpha*beta*J)*L≤eps*L:=by grind only
  by_cases hc:alpha*beta*J≤eps
  · exact hc
  · have lt:eps<alpha*beta*J:=by grind
    have q:=OrderedRing.mul_lt_mul_of_pos_right lt hL
    grind

#print axioms collinear_area_saturation
#print axioms strict_area_no_zero_face
#print axioms strict_margin_near_collinear
#print axioms fixed_triangle_area_floor
#print axioms macro_zero_face_obstruction
end LQG.SpinFoam.MatchedThetaLocalMetric
