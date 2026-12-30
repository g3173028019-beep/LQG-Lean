import Std
namespace LQG.Canonical.TaubPolymerHorizon

theorem triad_rates (sx cx sy cy : Rat) :
    2 * ((sx + sy) * cx - sx * cy) = 2 * sx * cx + 2 * (sy * cx - sx * cy) ∧
    2 * (2 * sx * cy + ((sx + sy) * cx - sx * cy)) = 2 * sx * cx + 2 * (sx * cy + cx * sy) := by
  constructor <;> grind

theorem compactified_roots (s q : Rat) (hq : 64 * (1-q) = s) :
    64 * ((-s*q)-(-s)) * (1-(-s*q)) = s*s*(1+s*q) ∧
    (-s)+1-2*(-s*q) = 1+s*(2*q-1) := by
  constructor
  · calc
      _ = s * (64*(1-q)) * (1+s*q) := by grind
      _ = _ := by rw [hq]
  · grind

theorem comparison_bounds (s q a u v : Rat)
    (ha : a = 1+s*q*q) (hu : 64*a*u = 1+s*q)
    (hv : a*v = 1+s*(2*q-1)+2*s*s*q*u) :
    a*(5-256*u) = (1-4*s)+4*s*(1-q)+5*s*q*q ∧
    a*(5*v-4) = (1-4*s*q*q)+5*s*(2*q-1)+10*s*s*q*u := by
  constructor
  · calc
      _ = 5*a-4*(64*a*u) := by grind
      _ = _ := by rw [hu, ha]; grind
  · calc
      _ = 5*(a*v)-4*a := by grind
      _ = _ := by rw [hv, ha]; grind

theorem strict_square_margin (j v : Rat) :
    6400*(v*v-25*j*j) = 256*(5*v-4)*(5*v+4)+625*(5-256*j*j)+971 := by grind

theorem fibre_gap_factor (j v Y : Rat) (h : v = 2*j*Y) :
    v*v-25*j*j = j*j*(2*Y-5)*(2*Y+5) := by rw [h]; grind

theorem vacuum_tidal_third (r t x y : Rat) (h : 2*r+t+2*x*x+4*x*y=0) :
    t+2*x*y = -2*(r+x*(x+y)) := by grind
end LQG.Canonical.TaubPolymerHorizon
