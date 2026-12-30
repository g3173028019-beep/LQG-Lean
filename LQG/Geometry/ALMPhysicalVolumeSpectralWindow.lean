import Lean

/-! True positive AL bulk volume after selecting narrow physical energy
shells, and its persistence on a fixed original clock interval. -/
namespace LQG.Geometry.ALMPhysicalVolumeSpectralWindow
open Lean.Grind

/-- An unsuccessful band has either very small selection mass or
very small conditional geometric probability. -/
theorem smallProduct (q p q0 p0 : Rat)
    (hq : 0≤q) (hp : 0≤p ∧ p≤1)
    (h0 : 0≤q0 ∧ 0≤p0)
    (h : ¬(q0≤q ∧ p0≤p)) :
    q*p≤q0+q*p0 := by
  by_cases hq0 : q0≤q
  · have hp0 : p≤p0 := by grind
    have h1 := OrderedRing.mul_nonneg hq (show 0≤p0-p by grind)
    grind
  · have h1 := OrderedRing.mul_nonneg hq (show 0≤1-p by grind)
    have h2 := OrderedRing.mul_nonneg hq h0.2
    grind

/-- Summing the previous dichotomy gives an absolute obstruction to
ALL bands being poor geometric preparations. -/
theorem poorBandSum (xs : List (Rat × Rat)) (q0 p0 : Rat)
    (h0 : 0≤q0 ∧ 0≤p0)
    (h : ∀ x ∈ xs, 0≤x.1 ∧ 0≤x.2 ∧ x.2≤1 ∧ ¬(q0≤x.1 ∧ p0≤x.2)) :
    (xs.map (fun x => x.1*x.2)).sum ≤
     (xs.length : Rat)*q0+p0*(xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0≤y.1 ∧ 0≤y.2 ∧ y.2≤1 ∧ ¬(q0≤y.1 ∧ p0≤y.2) := by
      intro y hy
      exact h y (by simp [hy])
    have h1 := ih ht
    have h2 := smallProduct x.1 x.2 q0 p0 hx.1 ⟨hx.2.1,hx.2.2.1⟩ h0 hx.2.2.2
    simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    grind

theorem selectBand (xs : List (Rat × Rat)) (q0 p0 c : Rat)
    (h0 : 0≤q0 ∧ 0≤p0) (hc : 0<c)
    (h : ∀ x ∈ xs, 0≤x.1 ∧ 0≤x.2 ∧ x.2≤1)
    (hm : (xs.map Prod.fst).sum=1)
    (hgeom : c≤(xs.map (fun x => x.1*x.2)).sum)
    (hcut : (xs.length : Rat)*q0+p0<c) :
    ∃ x ∈ xs, q0≤x.1 ∧ p0≤x.2 := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ x ∈ xs, 0≤x.1 ∧ 0≤x.2 ∧ x.2≤1 ∧ ¬(q0≤x.1 ∧ p0≤x.2) := by
    intro x hx
    have h1 := h x hx
    refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
    intro hh
    exact hn ⟨x,hx,hh⟩
  have hh := poorBandSum xs q0 p0 h0 hall
  rw [hm] at hh
  grind

/-- True projected amplitude remains at least half its initial
value when the finite physical clock phase approximation error is
at most half. This works for a noncommuting volume projector. -/
theorem positiveVolume (a e r : Rat) (ha : 0<a)
    (he : 0≤e ∧ 2*e≤a) (hr : a-e≤r) :
    0<r ∧ a^2/4≤r^2 := by
  have h1 := OrderedRing.mul_nonneg (show 0≤r-a/2 by grind)
      (show 0≤r+a/2 by grind)
  constructor <;> grind

/-- For a positive measured count mean m≥N pmin,
falling below N pmin/2 is a deviation at least half the mean.
No expectation of the unbounded local volume is needed. -/
theorem countDeviation (m N pmin s : Rat)
    (h : N*pmin≤m) (hs : s<N*pmin/2) :
    m/2<m-s := by grind

/-- Chebyshev normalizations with the actual Bernoulli upper variance
m give the displayed probability estimate, in division-free form. -/
theorem countingBound (m np v r : Rat)
    (hm : 0<m) (hn : 0<np ∧ np≤m) (hv : v≤m)
    (h : r*m^2≤4*v) (hr : 0≤r) :
    r*np≤4 := by
  have h1 := OrderedRing.mul_nonneg hr (show 0≤m-np by grind)
  have h2 := OrderedRing.mul_nonneg (show 0≤m by grind)
      (show 0≤r*m-r*np by grind)
  have h3 := OrderedRing.mul_nonneg (show 0≤m by grind)
      (show 0≤4*v-r*m^2 by grind)
  have h4 : r*m^2≤4*m := by grind
  have h5 : r*m≤4 := by
    apply Classical.byContradiction
    intro hc
    have hz := OrderedRing.mul_pos hm (show 0<r*m-4 by grind)
    grind
  grind

end LQG.Geometry.ALMPhysicalVolumeSpectralWindow
