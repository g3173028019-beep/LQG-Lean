import Std

/-! # Forbidden-region trace bound for the signed physical mLQC-I density
Conjugation from the angular space to the original bare-volume Hilbert
space involves a half derivative. Treating it as a pointwise multiplier
is incorrect; the two estimates here control its actual Fourier rows,
uniformly in the mode cutoffs. The continuum forbidden-region estimate
and resulting trace-class theorem are analytic in
tr-density-negative-spectrum.md. -/
namespace LQG.Phenomenology.TRForbiddenTrace
open Lean.Grind

private theorem square_bound {a p : Rat} (ha : 0≤a) (hap : a≤p) :
    a*a ≤ p*p := by
  have h1:0≤p-a := by grind
  have h2:0≤p+a := by grind
  have h:=Rat.mul_nonneg h1 h2
  grind

/-- Set j=|l|>0, p=|shift| and t=√(|l+shift|/|l|).
The actual periodic Fourier difference quotient is (t−1)².
Both signed inequalities on j*t² follow from triangle inequalities
for the old and new integer mode; t never needs a lower gap. -/
theorem far_row (j p t : Rat) (hj : 0≤j) (ht : 0≤t)
    (upper : j*t*t-j≤p) (lower : j-j*t*t≤p) :
    j*j*(t-1)*(t-1) ≤ p*p := by
  by_cases h:1≤t
  · have hv : 0≤t-1 := by grind
    have ha := Rat.mul_nonneg hj hv
    have hex := Rat.mul_nonneg ha ht
    have hap : j*(t-1)≤p := by grind
    have hb:=square_bound ha hap
    grind
  · have hv : 0≤1-t := by grind
    have ha := Rat.mul_nonneg hj hv
    have hex := Rat.mul_nonneg ha ht
    have hap : j*(1-t)≤p := by grind
    have hb:=square_bound ha hap
    grind

/-- Low pre-shift frequencies can approach zero after translation.
No division by the new frequency is allowed here. -/
theorem near_row (j p t : Rat) (hj : 0≤j) (ht : 0≤t)
    (upper : j*t*t-j≤p) :
    j*(t-1)*(t-1) ≤ 2*j+p := by
  have h:=Rat.mul_nonneg hj ht
  grind

/-- Reciprocal successive positive integers a=1/n, b=1/(n+1)
satisfy a−b=a*b. This gives a finite telescoping majorant without
a zeta-value oracle, preselected upper cutoff or integral test. -/
structure ReciprocalChain where
  coeff : Nat → Rat
  nonneg : ∀j, 0≤coeff j
  step : ∀j, coeff j - coeff (j+1)=coeff j*coeff (j+1)

def tail (v : Nat → Rat) (m : Nat) : Nat → Rat
  | 0 => 0
  | k+1 => tail v m k + v (m+k+1)*v (m+k+1)

theorem chain_tail (c : ReciprocalChain) (m k : Nat) :
    tail c.coeff m k ≤ c.coeff m - c.coeff (m+k) := by
  induction k with
  | zero => simp only [tail, Nat.add_zero]; grind
  | succ k ih =>
    let a := c.coeff (m+k)
    let b := c.coeff (m+k+1)
    have ha:0≤a := c.nonneg _
    have hb:0≤b := c.nonneg _
    have hs:a-b=a*b := c.step _
    have hp:=Rat.mul_nonneg ha hb
    have hab: b≤a := by grind
    have hsq:=Rat.mul_le_mul_of_nonneg_right hab hb
    change tail c.coeff m k + b*b ≤ c.coeff m-b
    change tail c.coeff m k ≤ c.coeff m-a at ih
    grind

/-- The majorant of the actual periodic Fourier tail, not only a
recursively postulated chain. The harmless +1 avoids dividing by the
zero mode removed in the normalized volume representation. -/
def harmonic : ReciprocalChain where
  coeff := fun n => ((n:Rat)+1)⁻¹
  nonneg := by
    intro n
    have hn : 0≤(n:Rat) := Rat.natCast_nonneg
    have hpos : 0<(n:Rat)+1 := by grind
    have h := Rat.inv_pos.mpr hpos
    grind
  step := by
    intro n
    have hn : 0≤(n:Rat) := Rat.natCast_nonneg
    have h0 : (n:Rat)+1≠0 := by grind
    have h1 : (n:Rat)+2≠0 := by grind
    have a:=Rat.mul_inv_cancel _ h0
    have b:=Rat.mul_inv_cancel _ h1
    have eq : ((n+1:Nat):Rat)+1 = (n:Rat)+2 := by grind
    rw [eq]
    grind

theorem true_reciprocal_tail (m k : Nat) :
    tail (fun n => ((n:Rat)+1)⁻¹) m k ≤ ((m:Rat)+1)⁻¹ -
      (((m+k:Nat):Rat)+1)⁻¹ := chain_tail harmonic m k

end LQG.Phenomenology.TRForbiddenTrace
#print axioms LQG.Phenomenology.TRForbiddenTrace.far_row
#print axioms LQG.Phenomenology.TRForbiddenTrace.near_row
#print axioms LQG.Phenomenology.TRForbiddenTrace.chain_tail

#print axioms LQG.Phenomenology.TRForbiddenTrace.true_reciprocal_tail
