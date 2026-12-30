import Std

/-! # Uniform scalar-clock propagation: the *physical* Fourier-energy cutoff
The kinematical inner product on the original angular waveform is weighted
by |j|, not uniform db. A travelling test of central signed frequency ±m
is controlled by its signed L² derivative residual even when m→∞ much
faster than the scalar frequency. All bounds below apply to an arbitrary
finite Fourier table, with its literal signed mode and Born weight.
The all-time propagation, including the conformal boundary, is analytic.
See tr-uniform-scalar-clock.md. -/
namespace LQG.Phenomenology.TRUniformClock
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem sep (m x e : R) (hm:0≤m) (hx:0≤x) (he:0≤e)
    (outside:x-m≥e*m ∨ m-x≥e*m) : e^2*m*x ≤ (1+e)*(x-m)^2 := by
  have ep : 0≤1+e := by grind
  have me:=OrderedRing.mul_nonneg hm he
  have xe:=OrderedRing.mul_nonneg hx he
  rcases outside with hi|lo
  · have a : 0≤x-(1+e)*m := by grind
    have b : 0≤(1+e)*x-m := by grind
    have := OrderedRing.mul_nonneg a b
    grind
  · have a : 0≤(1+e)*m-x := by grind
    have rem : 0≤m-x-e*m := by grind
    have p:=OrderedRing.mul_nonneg rem ep
    have p':=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=e)) hm
    have b : 0≤m-(1+e)*x := by grind
    have := OrderedRing.mul_nonneg a b
    grind

structure Mode (R:Type) where
  magnitude : R
  reversed : Bool
  weight : R

def mass (f:Mode R→R) : List (Mode R) → R
  | [] => 0
  | a::xs => f a + mass f xs

def badEnergy (j:Mode R) : R := if j.reversed then j.magnitude*j.weight else 0

def residual (m:R) (j:Mode R) : R :=
  (if j.reversed then (j.magnitude+m)^2 else (j.magnitude-m)^2)*j.weight

noncomputable def escaped (e m:R) (j:Mode R) : R := by
  classical exact if j.magnitude-m≥e*m ∨ m-j.magnitude≥e*m then j.magnitude*j.weight else 0

/-- Wrong-sign negative-frequency energy and relative-volume tail in the
*same* table; central m is arbitrary so this also covers the far GR wings. -/
theorem signed_clock_cutoff (e m:R) (hm:0≤m) (he:0≤e) (table:List (Mode R))
    (positive:∀j, j∈table → 0≤j.magnitude ∧ 0≤j.weight) :
    4*m*mass badEnergy table ≤ mass (residual m) table ∧
    e^2*m*mass (escaped e m) table ≤ (1+e)*mass (residual m) table := by
  classical
  induction table with
  | nil => simp [mass] <;> grind
  | cons j rest ih =>
    obtain ⟨pr, pw⟩ := positive j (by simp)
    have hr:=ih (fun k hk => positive k (by simp [hk]))
    let x:=j.magnitude; let w:=j.weight
    change 0≤x at pr; change 0≤w at pw
    have mx:=OrderedRing.mul_nonneg hm pr
    have nn:=OrderedRing.sq_nonneg (a:=x-m)
    have sqw:=OrderedRing.mul_nonneg nn pw
    have bad : 4*m*badEnergy j≤residual m j := by
      cases h:j.reversed <;> simp only [badEnergy,residual,h,Bool.false_eq_true,if_false,if_true]
      · change 4*m*0≤(x-m)^2*w; grind
      · change 4*m*(x*w)≤(x+m)^2*w; grind
    have lower : (x-m)^2*w ≤ residual m j := by
      cases h:j.reversed <;> simp only [residual,h,Bool.false_eq_true,if_false,if_true]
      · exact le_refl _
      · have z:=OrderedRing.mul_nonneg mx pw
        change (x-m)^2*w≤(x+m)^2*w; grind
    have low:=OrderedRing.mul_le_mul_of_nonneg_right lower (show 0≤1+e by grind)
    have tail : e^2*m*escaped e m j ≤ (1+e)*residual m j := by
      unfold escaped; split
      · next h =>
          have bound:=sep m x e hm pr he h
          have zz:=OrderedRing.mul_le_mul_of_nonneg_right bound pw
          change e^2*m*(x*w)≤(1+e)*residual m j; grind
      · have pos:=OrderedRing.mul_nonneg (show 0≤1+e by grind) sqw
        grind
    simp only [mass]; constructor <;> grind

/-- Difference between the *true* |D|^(1/2) angular transform and the
frozen √m Fourier multiplier, squared, with a=√|j| and b=√m. -/
theorem half_derivative (a b:R) (ha:0≤a) (hb:0≤b) :
    b^2*(a-b)^2 ≤ (a^2-b^2)^2 := by
  have ab:=OrderedRing.mul_nonneg ha hb
  have z:=OrderedRing.sq_nonneg (a:=a)
  have t:=OrderedRing.sq_nonneg (a:=a-b)
  have :=OrderedRing.mul_nonneg (show 0≤a^2+2*a*b by grind) t
  grind

end LQG.Phenomenology.TRUniformClock
#print axioms LQG.Phenomenology.TRUniformClock.signed_clock_cutoff
#print axioms LQG.Phenomenology.TRUniformClock.half_derivative
