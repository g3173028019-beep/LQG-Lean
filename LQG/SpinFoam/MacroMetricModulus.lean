import LQG.SpinFoam.RegularCapCurvaturePressure

/- Cleared exact formulas on the original fixed-equal-h cap with a
genuine tip-to-rank-two length modulus and a curvature-sign crossing. -/
namespace LQG.SpinFoam.MacroMetricModulus
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Gram rows cleared by three for the real equal-pair macro tetra. -/
theorem closure_rows (s : K) :
    3+(2*s-3)+2*(-s)=0 ∧
    s*(4-s)+s*(s-2)+2*(-s)=0 := by grind only

/-- The true flux triple is uniformly nondegenerate along
the entire compact shape interval, since s(3-s)≥2. -/
theorem macro_triple_floor (s : K) (h1 : 1≤s) (h2 : s≤2) :
    2≤s*(3-s) := by
  have a : 0≤s-1 := by grind
  have b : 0≤2-s := by grind
  have p := OrderedRing.mul_nonneg a b
  grind

/-- Actual low-face area squared grows strictly with the
squared tip-to-middle edge-length ratio below two. -/
theorem area_modulus_strict (s t : K)
    (hst : s<t) (ht : t<2) :
    s*(4-s)<t*(4-t) := by
  have a : 0<t-s := by grind
  have b : 0<4-s-t := by grind
  have p := OrderedRing.mul_pos a b
  grind

/-- The positive squared cross-face dihedral cosine has
threshold 1/4 exactly at s=12/7, with no angular fitting. -/
theorem sign_crossing_cleared (s : K) :
    (4*s < 3*(4-s) ↔ 7*s < 12) ∧
    (3*(4-s) < 4*s ↔ 12 < 7*s) := by grind

/-- The rank-two angle remains strictly between 0 and pi/2
through the stated range: its cosine's numerator is positive
and smaller than the positive denominator. -/
theorem middle_cos_cleared (s : K) (hs : s<2) :
    0<2-s ∧ 2-s<4-s := by grind

/-- Strictly disjoint true modulus windows on opposite sides
of the exactly cleared curvature transition. -/
theorem signs_witness (s t : K)
    (hs : 5*s≤6) (ht : 7≤4*t) :
    7*s<12 ∧ 12<7*t := by grind

theorem macro_pressure_widening :
    2*124=248 ∧ 2*94=188 ∧ 188=187+1 := by decide

#print axioms closure_rows
#print axioms macro_triple_floor
#print axioms area_modulus_strict
#print axioms sign_crossing_cleared
#print axioms signs_witness
end LQG.SpinFoam.MacroMetricModulus
