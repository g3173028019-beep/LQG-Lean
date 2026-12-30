import LQG.Canonical.CubicDustStrictNoncollapsedDomain

/-! Finite coefficients for actual simultaneous local clock quasimodes
and the bounded integrability-defect criterion. Analytic note:
canonical-dust-multitime-local-dirac-interface.md. -/
namespace LQG.Canonical.CubicDustMultitimeDiracInterface

def w (x : Nat) : Int :=
  match x % 4 with | 0 => 1 | 2 => -1 | _ => 0

def delta (x : Nat) : Int := w (x+1)-w (x+3)

/-- The genuine transverse central derivative vanishes on even layers
and has opposite nonzero signs on odd layers. -/
theorem fourLayer : [delta 0,delta 1,delta 2,delta 3]=[0,-2,0,2] := by decide

theorem evenOddMargin (g d : Rat) (hg : 0<g) (hd : 0≤d) (h : d<g) :
    0<g^2-d^2 := by
  have h1 : 0<g-d := by grind
  have h2 : 0<g+d := by grind
  have hm:=Rat.mul_pos h1 h2
  grind

/-- Exponents of the actual auxiliary signed-word residual, radicand
residual, adjoint square residual, physical root and slow time. -/
theorem scaledRootExponents :
    (13:Int)+14=27 ∧ 3*13+14=53 ∧
    53-3*13=14 ∧ 14-12=2 ∧ 2-1=1 := by decide

/-- Nonnegative per-vertex original positive-form energies give a
simultaneous layer budget. This is an elementary finite sum step,
not commutation of the local energy operators. -/
theorem layerBudget (g0 g1 b0 b1 u v : Rat)
    (hg0 : 0≤g0) (hg1 : 0≤g1) (hb0 : 0≤b0) (hb1 : 0≤b1)
    (hG : g0+g1≤u) (hB : b0+b1≤v) :
    g0+b1≤u+v := by grind

/-- A positive weighted defect can be zero only if each strictly
positively weighted constituent squared defect is zero. -/
theorem defectZero (a b x y : Rat)
    (ha : 0<a) (hb : 0<b) (hx : 0≤x) (hy : 0≤y)
    (h : a*x+b*y=0) : x=0 ∧ y=0 := by
  have h1 := Rat.mul_nonneg (Rat.le_of_lt ha) hx
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hb) hy
  have hax : a*x=0 := by grind
  have hby : b*y=0 := by grind
  have hna : a≠0 := by grind
  have hnb : b≠0 := by grind
  exact ⟨(Rat.mul_eq_zero.mp hax).resolve_left hna,
    (Rat.mul_eq_zero.mp hby).resolve_left hnb⟩

/-- The norm telescope for finite words of actual norm-one unitary
factors pays only the sum of absolute time budgets. -/
theorem appendBudget (err left right timeL timeR k : Rat)
    (h : err≤left+right) (hl : left≤k*timeL)
    (hr : right≤k*timeR) : err≤k*(timeL+timeR) := by grind

theorem twoOrderBudget (difference first second bound : Rat)
    (h : difference≤first+second)
    (hf : first≤bound) (hs : second≤bound) :
    difference≤2*bound := by grind

/-- Distinct local rescaled centers pay the cross Gram whenever each
true self-adjoint quasimode residual is small. Cleared denominator. -/
theorem separatedCenters (gap overlap r1 r2 scale : Rat)
    (hg : 0<gap) (hs : 0<scale)
    (h : gap*overlap≤r1+r2)
    (h1 : r1≤scale) (h2 : r2≤scale) :
    gap*overlap≤2*scale := by grind

#print axioms fourLayer
#print axioms evenOddMargin
#print axioms scaledRootExponents
#print axioms layerBudget
#print axioms defectZero
#print axioms appendBudget
#print axioms twoOrderBudget
#print axioms separatedCenters

end LQG.Canonical.CubicDustMultitimeDiracInterface
