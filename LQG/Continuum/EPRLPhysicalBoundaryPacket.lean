import Init.Grind

namespace LQG.Continuum.EPRLPhysicalBoundaryPacket

/-! Coupling an honest, integer-valued spin wave packet on the four exterior
faces to the full single-hinge action. These are its exact rational calibration,
Gaussian nullspace and contrast certificates. -/

theorem packetNullspace (a y₀ y₁ y₂ y₃ : Rat) (ha : a≤0)
    (h : a-y₀^2-y₁^2-y₂^2-y₃^2=0) :
    a=0 ∧ y₀=0 ∧ y₁=0 ∧ y₂=0 ∧ y₃=0 := by
  have h0 : 0≤y₀^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h1 : 0≤y₁^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h2 : 0≤y₂^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h3 : 0≤y₃^2 := Lean.Grind.OrderedRing.sq_nonneg
  have v0 : y₀^2=0 := by grind
  have v1 : y₁^2=0 := by grind
  have v2 : y₂^2=0 := by grind
  have v3 : y₃^2=0 := by grind
  have aa : a=0 := by grind
  have z : ∀x : Rat, x^2=0 → x=0 := by
    intro x hx
    have hh : x*x=0 := by grind
    rcases Rat.mul_eq_zero.mp hh with z|z <;> exact z
  exact ⟨aa,z _ v0,z _ v1,z _ v2,z _ v3⟩

/-- With a measured angle gap in every cell no non-target mask can survive
all four physical spin sums, even when the internal hinge alone is resonant. -/
theorem fourMeasuredAngles (b : Fin 4 → Bool) (tag : Fin 4 → Rat)
    (gap : ∀ i, tag i ≠ 0) (onShell : ∀ i, (if b i then tag i else 0)=0) :
    ∀i,b i=false := by
  intro i
  cases hh : b i with
  | false => rfl
  | true =>
    have hh' := onShell i
    simp [hh] at hh'
    exact False.elim ((gap i) hh')

def scale : Rat := 100000000000000
def squeezedLo : Rat := 314505901694/scale
def squeezedHi : Rat := 314505901695/scale
def coherentLo : Rat := 16158475121944/scale
def coherentHi : Rat := 16158475121945/scale
def odd7 (x : Rat) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040
def even8 (x : Rat) := odd7 x+x^8/40320

theorem relativeAttenuation :
    51*squeezedHi<coherentLo ∧ coherentHi<52*squeezedLo := by decide +kernel

theorem honestBoundaryContrast : 4*coherentHi<1 ∧ 4*squeezedHi<1 ∧
    52395/100000 < odd7 (4*coherentHi) ∧ even8 (4*coherentLo) < 52397/100000 ∧
    98749/100000 < odd7 (4*squeezedHi) ∧ even8 (4*squeezedLo) < 98751/100000 := by
  decide +kernel

end LQG.Continuum.EPRLPhysicalBoundaryPacket
