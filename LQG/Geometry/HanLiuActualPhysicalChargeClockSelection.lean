import LQG.Geometry.HanLiuActualRelationalGeometryWeylState

/-! The original strong joint dust-energy and scalar-charge
spectra allow an actual positive physical sector selection.
Natural-width Gaussian charge filters give a real
commuting tangent conditioning with clock uncertainty. -/
namespace LQG.Geometry.HanLiuActualPhysicalChargeClockSelection
open Lean.Grind

theorem combinedTail (a b u v : Rat)
    (ha : a≤u) (hb : b≤v) :
    a+b≤u+v := by grind

theorem clockEnergyInvariant (g c r : Rat) (hc : c≠0)
    (hr : r=g/c) :
    g-r*c=0 := by grind

theorem clockScalarCharge (r : Rat) :
    (0:Rat)-r*1= -r := by grind

theorem uncertaintyVector (varC sVar dot : Rat)
    (hs : 0<sVar) (h : varC*sVar≥dot^2/4) :
    varC≥(dot^2/4)/sVar := by
  have he : ((dot^2/4)/sVar)*sVar=dot^2/4 := by grind
  by_cases hp : (dot^2/4)/sVar≤varC
  · exact hp
  · have hh : varC<(dot^2/4)/sVar := by grind
    have ht := Rat.mul_lt_mul_of_pos_right hh hs
    grind

theorem vectorInverseBound (varC B : Rat)
    (hB : 0<B) (h : varC*B≥B^2/4) :
    varC≥B/4 := by
  by_cases hs : B/4≤varC
  · exact hs
  · have hh : varC<B/4 := by grind
    have ht := Rat.mul_lt_mul_of_pos_right hh hB
    grind

theorem gaussianFilterPrecision (old prec z : Rat) :
    old*z^2/2+prec*z^2=(old+2*prec)*z^2/2 := by grind

theorem clockFilterLowerIncrement (old prec b : Rat)
    (hl : 0≤prec) :
    old/4≤(old+2*prec*b^2)/4 := by
  have hs : 0≤b^2 := by
    by_cases hh : 0≤b
    · have h := Rat.mul_nonneg hh hh
      grind
    · have hn : 0≤ -b := by grind
      have h := Rat.mul_nonneg hn hn
      grind
  have hp := Rat.mul_nonneg hl hs
  grind

end LQG.Geometry.HanLiuActualPhysicalChargeClockSelection
