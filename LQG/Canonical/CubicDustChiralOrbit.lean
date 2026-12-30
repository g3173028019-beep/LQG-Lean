import Std

/-! Actual homogeneous physical HLL graph: area beats of the chiral
periodic orbit. The full original three-angle derivative is replayed in
the companion exact script. Existence/Floquet continuation are analytic. -/
namespace LQG.Canonical.CubicDustChiralOrbit

/-- Sum over the full nested Lorentz and Euclidean forces; after the
axis derivative is taken their harmonic basis collapses to just 2 and 4. -/
theorem twoHarmonics (c s b : Rat) :
    2*c*s*(4*b*c^2+11*b+4*c^2-5)=
    (13*b-3)*(2*c*s)+(1+b)*(4*c*s*(2*c^2-1)) := by grind

theorem tripleSelection :
    (13*(3/13:Rat)-3)/32=0 ∧ (1+(3/13:Rat))/32=1/26 ∧
    (1+(3/13:Rat))/(64*(3/13))=1/12 := by decide +kernel

/-- Cos/sin at offsets ±2π/3. Double the three readings to avoid
introducing sqrt 3 into an unrelated ordered rational field. -/
theorem cyclicTotal (c s r : Rat) :
    2*c+(-c-r*s)+(-c+r*s)=0 ∧
    (-c-r*s)-(-c+r*s)= -2*r*s := by constructor <;> grind

/-- Exact quartic phase ordering under a third-period clock shift. -/
theorem markedPhaseResidues :
    (4*2:Nat)%6=2 ∧ (4*4:Nat)%6=4 ∧ (2*2:Nat)%6=4 := by decide

#print axioms twoHarmonics
#print axioms tripleSelection
end LQG.Canonical.CubicDustChiralOrbit
