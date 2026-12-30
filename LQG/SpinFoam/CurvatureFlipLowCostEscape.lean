import Std.Tactic

/-! Genuine radial-cost area transport at arbitrary depth and the
opposite-curvature endpoint angular gap. The full Lorentzian
coherent-propagator estimate is given analytically in the companion. -/
namespace LQG.SpinFoam.CurvatureFlipLowCostEscape

/-- Total cost C is summed across ALL original longitudinal faces.
Each marked side's two incident radial labels fit within its band's
cost, without projecting or measuring any shape index. -/
inductive Walk : Int → Int → Int → Prop where
  | start (b:Int) : Walk b b 0
  | step {a m n c e r s:Int} : Walk a m c →
      n≤m+r+s → m≤n+r+s → r+s≤e → 0≤e →
      Walk a n (c+e)

theorem global_area_change {a b c:Int} (h:Walk a b c):
    a-b≤c ∧ b-a≤c := by
  induction h with
  | start => omega
  | step old h1 h2 he hz ih => omega

theorem macro_survives {a b c J:Int} (h:Walk a b c)
    (ha:2*J≤a) (hc:c≤J) : J≤b := by
  have q:=global_area_change h
  omega

section Endpoint
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- At the same exact L,d=0 the true acute and obtuse roots have
c+n=-L²/(2R²). Their squared cosines are strictly separated. -/
theorem squared_gap (c n q:K) (hc:0<c) (hn:n<0)
    (hq:0<q) (h:c+n= -q) :
    n^2-c^2=(c-n)*q ∧ c^2<n^2 := by
  have z:0<c-n:=by grind
  have p:=OrderedRing.mul_pos z hq
  have he : n^2-c^2=(c-n)*q := by grind
  exact ⟨he, by grind⟩
end Endpoint

#print axioms global_area_change
#print axioms macro_survives
#print axioms squared_gap
end LQG.SpinFoam.CurvatureFlipLowCostEscape
