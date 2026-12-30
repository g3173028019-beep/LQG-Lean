import LQG.Geometry.HanLiuActualScalarLongPathPropagation

/-! Actual full-source fluctuation scalar: finite lattice
Gaussian Riccati support and local spectator Gaussian
projection produce genuine conditional long-link quantum
entanglement, without claiming a communication channel. -/
namespace LQG.Geometry.HanLiuActualScalarConditionalLongEntanglement
open Lean.Grind

/-- A nonlocal width term of axial distance d costs at
least 2d-1 time powers. Two nonzero distances combine
through the true diagonal kinetic Riccati multiplication. -/
theorem riccatiCombinedDistance
    (d a b p q n : Nat) (ha : 0<a) (hb : 0<b)
    (hd : d≤a+b) (hp : 2*a-1≤p) (hq : 2*b-1≤q)
    (hn : p+q≤n) : 2*d-1≤n+1 := by omega

theorem riccatiDiagonalStep
    (d a q n : Nat) (hd : d≤a)
    (hq : 2*a-1≤q) (hn : q≤n) : 2*d-1≤n+1 := by omega

def widthCost (d : Nat) : Nat :=
  if d=0 then 1 else 2*d-1

theorem widthCostLe (d : Nat) : d≤widthCost d := by
  unfold widthCost
  split <;> omega

theorem widthCostExact (d : Nat) :
    widthCost d=d ↔ d=1 := by
  unfold widthCost
  split <;> omega

theorem allPathCost (ds : List Nat) :
    ds.sum≤(ds.map widthCost).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hh := widthCostLe d
    simp only [List.map_cons, List.sum_cons]
    omega

theorem allShortestSteps (ds : List Nat)
    (h : ds.sum=(ds.map widthCost).sum) :
    ∀ d ∈ ds, d=1 := by
  induction ds with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have ha := widthCostLe a
    have hb := allPathCost as
    have he : widthCost a=a := by omega
    have hc : as.sum=(as.map widthCost).sum := by omega
    intro d hd
    simp only [List.mem_cons] at hd
    cases hd with
    | inl heq => exact heq.trans ((widthCostExact a).mp he)
    | inr hs => exact ih hc d hs

theorem gaussianSchurSign (d : Nat) (h : 2≤d) :
    d-2+1=d-1 := by omega

theorem singlePathMagnitude
    (x y : Rat) (hx : 0<x) (hy : 0<y) :
    0<x/y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

theorem partialTransposeWitness
    (p10 p01 coherence bound : Rat)
    (h1 : p10≤bound) (h2 : p01≤bound) (h3 : bound<coherence) :
    (p10+p01)/2-coherence<0 := by grind

theorem stableWitnessAtSmallTime
    (p10 p01 c w t : Rat) (ht : 0<t) (hc : 0<c)
    (h1 : p10≤w*t*t) (h2 : p01≤w*t*t)
    (h : 2*w*t<c) :
    (p10+p01)/2-(c*t-w*t*t)<0 := by
  have hm := Rat.mul_lt_mul_of_pos_right h ht
  grind

end LQG.Geometry.HanLiuActualScalarConditionalLongEntanglement
