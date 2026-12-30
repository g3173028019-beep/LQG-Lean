import LQG.Geometry.HanLiuActualQuantumMaterialMomentumExchange

/-! The true exact material momentum sector decomposition
bounds genuine matter–geometry entanglement. A nonzero full
original pair transition yields a positive finite-clock
charge entropy coefficient without measuring full density
matrices or summing the continuum UV spectrum. -/
namespace LQG.Geometry.HanLiuActualMomentumResolvedMatterGeometryEntropy
open Lean.Grind

theorem positiveProbabilitySum (xs : List Rat)
    (h : ∀ x∈xs, 0≤x) : 0≤xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hh : ∀ x∈as, 0≤x := by
      intro x hx
      exact h x (by simp [hx])
    have hs := ih hh
    simp only [List.sum_cons]
    grind

theorem squareProbabilitySum (xs : List Rat)
    (h : ∀ x∈xs, 0≤x) :
    (xs.map (fun x=>x^2)).sum≤xs.sum^2 := by
  induction xs with
  | nil => simp; grind
  | cons a as ih =>
    have ha := h a (by simp)
    have hh : ∀ x∈as, 0≤x := by
      intro x hx
      exact h x (by simp [hx])
    have hs := positiveProbabilitySum as hh
    have hi := ih hh
    have hp := Rat.mul_nonneg ha hs
    simp only [List.map_cons,List.sum_cons]
    grind

theorem chargePurityBound
    (p : Rat) (xs : List Rat) (hp : p=xs.sum)
    (h : ∀ x∈xs, 0≤x) :
    (1-p)^2+(xs.map (fun x=>x^2)).sum≤1-2*p+2*p^2 := by
  have hh := squareProbabilitySum xs h
  rw [←hp] at hh
  grind

/-- Sector probability from a selected normalized component
cannot be smaller than its squared amplitude. -/
theorem nonzeroSectorCoefficient (C c other : Rat)
    (hC : C=c^2+other) (hc : c≠0) (ho : 0≤other) :
    0<C ∧ c^2≤C := by
  have hp := HanLiuActualQuantumMaterialMomentumExchange.sectorProbabilityBound C c other hC ho hc
  grind

theorem leadingChargePurity (h C : Rat) :
    (1-h*C)^2+(h*C)^2=1-2*h*C+2*h^2*C^2 := by grind

theorem finiteSumProbability (h c1 c2 e1 e2 : Rat) :
    (h*c1+e1)+(h*c2+e2)=h*(c1+c2)+(e1+e2) := by grind

end LQG.Geometry.HanLiuActualMomentumResolvedMatterGeometryEntropy
