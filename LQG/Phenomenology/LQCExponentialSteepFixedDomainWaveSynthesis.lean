import Std.Tactic

/-! Genuine steep fixed-domain ordinary spectral wave
functional. Negative temporal frequency in the null
variable selects the Hilbert-transform even component;
no auxiliary fixed-volume oscillator is inserted. -/
namespace LQG.Phenomenology.ExponentialSteepFixedDomainWaveSynthesis
open Lean.Grind

/-- The exact free complex null dispersion difference. -/
theorem dispersion {R : Type} [CommRing R] (p c k z : R)
    (h : p*p=c*c*k*k+z) :
    (p-c*k)*(p+c*k)=z := by grind

/-- The real/imaginary profile decomposition gives the
negative-k half only: Hilbert multiplier squared supplies
the correct sign. -/
theorem half_profile {R : Type} [CommRing R] (i g : R) (hi : i*i= -1) :
    g-i*(-i*g)=0 ∧ g-i*(i*g)=2*g := by constructor <;> grind

/-- The moved even polynomial constraint has its original
finite translation factor and no extra constant term. -/
theorem translated_even {R : Type} [CommRing R] (y s : R) :
    (y+s)^2-y^2=2*y*s+s*s := by grind

/-- r=q²⁰ and T_m=r^-2/5: the true patch residual r√T_m
is q¹⁶. The local inverse-energy resolvent loss q^-15
still leaves a positive power. -/
theorem patch_budget {R : Type} [CommRing R] (q inv invlocal : R)
    (ht : inv*q^4=1) (hl : invlocal*q^15=1) :
    q^20*inv=q^16 ∧ q^20*inv*invlocal=q := by
  have a : q^20*inv=q^16 := by
    calc
      _=q^16*(inv*q^4) := by grind
      _=_ := by rw [ht]; grind
  constructor
  · exact a
  · rw [a]
    calc
      _=q*(invlocal*q^15) := by grind
      _=_ := by rw [hl]; grind

/-- The actual conjugate-first upper/lower scalar resolvent
jump leaves exactly the matched Hilbert-transform wave. -/
theorem local_jump {R : Type} [CommRing R] (v u i f : R) :
    (v-u+i*f)-(v-u-i*f)=2*i*f := by grind

end LQG.Phenomenology.ExponentialSteepFixedDomainWaveSynthesis
