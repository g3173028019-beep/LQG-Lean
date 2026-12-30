import Std.Tactic
/-! Metric for all physical flags, with P and the flag's middle vertex
reflection partners. Angular existence over the reals uses the IVT;
this leaf verifies the ordered-field identities and physical margins. -/
namespace LQG.SpinFoam.CompleteStarCapMetric
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- `l` is half the axis length; r,s are the perpendicular radii. -/
def chord (r s c:K):K:=r^2+s^2-2*r*s*c
def gram (r s l c:K):K:=(r*s)^2*(1-c^2)+l^2*chord r s c

theorem endpoints (r s l:K) : gram r s l 1=(l*r-l*s)^2 ∧
    gram r s l 0 = (r*s)^2+l^2*(r^2+s^2) := by
  constructor <;> unfold gram chord <;> grind only

theorem torsion_factor (r s l u v:K) : gram r s l u - gram r s l v =
    (v-u)*((r*s)^2*(u+v)+2*l^2*r*s) := by
  unfold gram chord
  grind only

/-- On 0≤u<v the actual angle root is unique. -/
theorem strictly_antitone (r s l u v:K) (hr:0<r) (hs:0<s) (hl:0<l)
    (hu:0≤u) (hv:u<v) : gram r s l v < gram r s l u := by
  have rs:=OrderedRing.mul_pos hr hs
  have ll:=OrderedRing.mul_pos hl hl
  have rsrs:=OrderedRing.mul_pos rs rs
  have a:=OrderedRing.mul_nonneg (Preorder.le_of_lt rsrs) (show 0≤u+v by grind)
  have b:=OrderedRing.mul_pos ll rs
  have c:0<(r*s)^2*(u+v)+2*l^2*r*s:=by grind only
  have d:=OrderedRing.mul_pos (show 0<v-u by grind) c
  have h:=torsion_factor r s l u v
  grind only

/-- A root fixes a single actual shared peripheral chord. This quadratic
uses squared lengths, so the smaller algebraic root can also be used. -/
theorem chord_law (r s l a c:K) (h:gram r s l c=4*a^2) :
    (chord r s c)^2 - (2*(r^2+s^2)+4*l^2)*chord r s c +
      (r^2-s^2)^2 +16*a^2 = 0 := by
  unfold gram chord at *
  grind only

/-- The determinant (6V/L)^2 in fact stays above a fixed macro scale,
not merely nonzero at each individual label. -/
theorem volume_floor (r s l a c:K) (hr:0≤r) (hs:0≤s) (hl:0≤l)
    (hc:-1≤c) (h:gram r s l c=4*a^2) :
    4*a^2-(l*r+l*s)^2 ≤ (r*s)^2*(1-c^2) := by
  have rr:=OrderedRing.mul_nonneg hr hs
  have ll:=OrderedRing.mul_nonneg hl hl
  have p:=OrderedRing.mul_nonneg ll rr
  have q:=OrderedRing.mul_nonneg p (show 0≤1+c by grind)
  unfold gram chord at h
  grind only

/-- Cross-multiplied interval constants, with no native-decision axiom. -/
theorem uniform_box : 4*400-25=63*25 ∧ 16900^2 < 40000^2 ∧ 25 < 4*1600 := by decide
#print axioms endpoints
#print axioms strictly_antitone
#print axioms chord_law
#print axioms volume_floor
end LQG.SpinFoam.CompleteStarCapMetric
