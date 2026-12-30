import LQG.SpinFoam.FusedChargeComparablePressure

namespace LQG.SpinFoam.UnrestrictedChargePhysicalColumns

/-- Extra Hilbert–Schmidt count for every allowed outgoing shift can be
paid by the larger of the two true D/E domains; together with the ordinary
rank min the total loss is no more than the sum of their maximal logs. -/
theorem double_shape_charge_budget (x u z v : Int) :
  min (min x u) (min z v) + min (max u v) (max x z)
     ≤ max x u + max z v := by omega

theorem crossed_pair_global (x u y e : Int)
   (hh : 0≤x ∧ 0≤u ∧ 0≤y ∧ 0≤e)
   (hu : u≤max x y+e) (hfar : y+e<x → x≤u+e) :
   -5*y-11*e ≤ 11*(x+u)-16*max x u := by omega

theorem crossed_pair_far (x u y e : Int) (d : y+e<x)
   (hu : u≤max x y+e) (hl : x≤u+e) :
   6*x-11*e ≤ 11*(x+u)-16*max x u := by omega

/-- Charged column alternative still strictly improves the extreme-only
direction of the full middle-site magnetic estimate. The epsilon rounding
e is explicit and independent of outgoing/radial cutoffs at fixed source. -/
theorem full_charge_excess (x u z v y e : Int)
    (hn : 0≤x ∧ 0≤u ∧ 0≤z ∧ 0≤v ∧ 0≤y ∧ 0≤e)
    (hu : u≤max x y+e) (hv : v≤max z y+e)
    (hx : y+e<x → x≤u+e) (hz : y+e<z → z≤v+e) :
  6*(x-10*y)-40*e ≤
   11*(x+u+z+v)-8*(max x u+max z v)-36*y
    -8*min (min x u) (min z v)-8*min (max u v) (max x z) := by
  have B := double_shape_charge_budget x u z v
  have U := crossed_pair_global x u y e (by omega) hu hx
  have V := crossed_pair_global z v y e (by omega) hv hz
  by_cases d : y+e<x
  · have F := crossed_pair_far x u y e d hu (hx d)
    omega
  · omega

/-- After the actual bipartite incidence sum, the true outgoing and radial
column bins are jointly summable. 1/50 is a conservative log margin. -/
theorem charged_column_coercivity (X Y P : Int)
    (hY : 0≤Y) (hP : 0≤P) (hb : 3*X≤40*Y+P) :
    24*(X+Y) ≤ 400*Y+450*P := by omega

#print axioms double_shape_charge_budget
#print axioms full_charge_excess
#print axioms charged_column_coercivity
end LQG.SpinFoam.UnrestrictedChargePhysicalColumns
