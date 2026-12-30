import Std
namespace LQG.Phenomenology.ThiemannClockDensityBackaction
open Std Lean.Grind
/-- Decay of each absolute current band out from the two exceptional rows. -/
theorem order_current_band (x y r : Rat) :
  4*((x+r/2)^2*y*(y+r)-(y+r/2)^2*x*(x+r))=
    r^2*(y-x)*(x+y+r) := by grind
/-- A sharp three-bin Hubble readout on a real, simple density level,
discarding the result, changes its immediate repeat probability. -/
theorem signed_disturbance (p : Rat) :
  1-(p^2+(1-2*p)^2+p^2)=4*p-6*p^2 := by grind
theorem three_bin_floor (p : Rat) (h : 36/1000≤p) (k : p≤1/2) :
    136/1000 ≤ 1-(p^2+(1-2*p)^2+p^2) := by
  have a:=OrderedRing.mul_nonneg (by grind : 0≤p-36/1000)
    (by grind : 0≤4-6*(p+36/1000))
  grind
/-- Uniform finite N repeated-instrument estimate used by the clock-Zeno proof. -/
theorem repeated_postselection (q : Rat) (hq : 0≤q) (hj:q≤1) (m:Nat) :
  0≤q^m ∧ q^m≤1 ∧ 1-q^m≤(m:Rat)*(1-q) := by
  induction m with
  | zero => simp <;> grind
  | succ m ih =>
    obtain ⟨a,b,c⟩:=ih
    have u:=OrderedRing.mul_nonneg a hq
    have v:=OrderedRing.mul_nonneg (by grind:0≤1-q^m) hq
    have z:=OrderedRing.mul_nonneg (by grind:0≤1-q^m) (by grind:0≤1-q)
    simp only [Semiring.pow_succ,Semiring.natCast_succ]
    grind
end LQG.Phenomenology.ThiemannClockDensityBackaction
#print axioms LQG.Phenomenology.ThiemannClockDensityBackaction.repeated_postselection