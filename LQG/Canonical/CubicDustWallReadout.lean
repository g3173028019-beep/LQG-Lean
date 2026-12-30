import Std

namespace LQG.Canonical.CubicDustWallReadout

/-- In the one-site wall chart u=√R_i, x is Ω_ij/(4 h_j),
y is the contribution to \dot h_j from all k≠i, and f=F'_j(h_j).
Neither regular part is discarded. -/
structure Leg where
  x : Rat
  y : Rat
  f : Rat

def normal (rs : List Leg) : Rat := (rs.map (·.x)).sum
def others (u : Rat) (rs : List Leg) : Rat :=
  (rs.map (fun r => r.f*(-r.x+u*r.y))).sum
def straight (rs : List Leg) : Rat := (rs.map (fun r => r.f*r.x)).sum
def regular (rs : List Leg) : Rat := (rs.map (fun r => r.f*r.y)).sum

theorem splitEveryPartner (u : Rat) (rs : List Leg) :
    others u rs = -straight rs + u*regular rs := by
  induction rs with
  | nil => simp [others,straight,regular] <;> grind
  | cons h t ih =>
    change h.f*(-h.x+u*h.y)+others u t =
      -(h.f*h.x+straight t)+u*(h.f*h.y+regular t)
    rw [ih]
    grind

/-- If the normal is nonzero this exact finite identity solves for
the missing local slope using only functions analytic in u² and u. -/
theorem exposedSlope (u d : Rat) (rs : List Leg)
    (h : normal rs*d + others u rs = 0) :
    normal rs*d = straight rs - u*regular rs := by
  rw [splitEveryPartner] at h
  grind

/-- The time pair (τ,τ/16) has leading intensities in ratio 4:1.
Conservative rational bounds on their perturbed amplitudes: a,b
are measured in units √c τ^(1/4); allow 25% intensity error. -/
theorem amplitudeGap (a b : Rat) (ha : a≥0) (hb : b≥0)
    (hlo : 3/4 ≤ a*a) (hhi : b*b ≤ 5/16) :
    1/5 < a-b := by
  have A : 4/5 < a := by
    by_cases hh : 4/5 < a
    · exact hh
    · have hx : 0≤4/5-a := by grind
      have hy : 0≤4/5+a := by grind
      have hm := Rat.mul_nonneg hx hy
      grind
  have B : b < 3/5 := by
    by_cases hh : b < 3/5
    · exact hh
    · have hx : 0≤b-3/5 := by grind
      have hy : 0≤b+3/5 := by grind
      have hm := Rat.mul_nonneg hx hy
      grind
  grind

theorem exactRatio : (1/2 : Rat) / (1-1/16)=8/15 ∧
    (1/5 : Rat) / (1-1/16)=16/75 ∧ (1/2 : Rat)^4=1/16 := by decide +kernel

end LQG.Canonical.CubicDustWallReadout