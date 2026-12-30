import Std.Tactic
/-! True seventh/eighth cap hinge, with its other two physical faces
required to have equal areas. Elementary identities over the real order
field, not an assertion about the unintegrated or full EPRL amplitude. -/
namespace LQG.SpinFoam.MetricOneRingHingeExclusion
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Four times the Euclidean area squared of the triangle from the
axis point `t` to the two vertices at radii `r,s`, midpoint-relative
axial offsets `d,e` and relative transverse cosine `h`. -/
def radialGram (r s d e h t : K) : K :=
  ((d-t)^2+r^2)*((e-t)^2+s^2)-((d-t)*(e-t)+r*s*h)^2

def offset (r s d e:K):K:=d*s^2+e*r^2
def twist (r s d e:K):K:=(d+e)*r*s

theorem face_difference (r s d e h l:K) :
    radialGram r s d e h (-l) - radialGram r s d e h l =
      4*l*(offset r s d e-twist r s d e*h) := by
  unfold radialGram offset twist
  grind only

/-- Exact dihedral-independent hinge discriminant. No division at
vanishing coefficients, collinear faces or endpoints with d+e=0. -/
theorem discriminant (r s d e:K) :
    (offset r s d e)^2-(twist r s d e)^2 =
      (s^2-r^2)*(d^2*s^2-e^2*r^2) := by
  unfold offset twist
  grind only

private theorem square_nonneg (x:K) : 0≤x^2 := by
  by_cases H:0≤x
  · have z:=OrderedRing.mul_nonneg H H
    grind only
  · have H':0≤ -x:=by grind
    have z:=OrderedRing.mul_nonneg H' H'
    grind only

theorem no_real_twist (r s d e h:K) (h1:r^2<s^2)
    (h2:e^2*r^2<d^2*s^2) (hc:h^2≤1) :
    offset r s d e ≠ twist r s d e*h := by
  intro hz
  have hp:=OrderedRing.mul_pos (show 0<s^2-r^2 by grind) (show 0<d^2*s^2-e^2*r^2 by grind)
  have hq:=OrderedRing.mul_nonneg (square_nonneg (twist r s d e)) (show 0≤1-h^2 by grind)
  have hpos:0<(offset r s d e)^2-(twist r s d e)^2:=by
    rw [discriminant]; exact hp
  have he:(twist r s d e)^2-(twist r s d e*h)^2 = (twist r s d e)^2*(1-h^2):=by grind only
  rw [hz] at hpos
  have hneg:0≤(twist r s d e)^2-(twist r s d e*h)^2:=by rw [he]; exact hq
  grind only

theorem two_face_obstruction (r s d e h l:K) (hl:0<l) (h1:r^2<s^2)
    (h2:e^2*r^2<d^2*s^2) (hc:h^2≤1):
    radialGram r s d e h (-l) ≠ radialGram r s d e h l := by
  intro he
  have hd:=face_difference r s d e h l
  rw [he] at hd
  have hbad:=no_real_twist r s d e h h1 h2 hc
  have pos:0<4*l:=by grind
  by_cases hh:0<offset r s d e-twist r s d e*h
  · have t:=OrderedRing.mul_pos pos hh
    grind only
  · have hn:0<twist r s d e*h-offset r s d e := by grind
    have t:=OrderedRing.mul_pos pos hn
    have hrev:4*l*(twist r s d e*h-offset r s d e) = -(4*l*(offset r s d e-twist r s d e*h)):=by grind only
    grind only

/-- Uniform margin of the true matching area ratios and B,C boxes:
not merely a punctured condition at a sampled real geometry. -/
theorem box_margin (ax ay b2 c2:K) (hax:3*ay≤5*ax) (hr:9*b2≤4*c2)
    (hc:0≤c2) (hy:0≤ay) : 27*ay*b2 ≤ 20*ax*c2 := by
  have a:=OrderedRing.mul_nonneg (show 0≤5*ax-3*ay by grind) hc
  have b:=OrderedRing.mul_nonneg hy (show 0≤4*c2-9*b2 by grind)
  grind only

theorem tilted_face_ratio : 9*2887 < 25*1271 ∧ 9*1271 < 25*2887 := by decide

#print axioms face_difference
#print axioms no_real_twist
#print axioms two_face_obstruction
#print axioms box_margin
end LQG.SpinFoam.MetricOneRingHingeExclusion
