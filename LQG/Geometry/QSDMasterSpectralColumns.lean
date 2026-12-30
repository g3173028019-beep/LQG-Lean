/- Exact finite operator-word and scalar cutoff algebra supporting the
published Master column spectral measure and the critical positive window.
Closed operators, polar decompositions and spectral integrals are proved
analytically in the corresponding project note, not assumed native Lean. -/
namespace LQG.Geometry.QSDMasterSpectralColumns
def iterate {A:Type} (f:A→A) : Nat → A → A
 | 0, a => a
 | n+1, a => f (iterate f n a)
theorem rectangular_power {A B:Type} (c:A→B) (d:B→A) (n:Nat) (x:A) :
 iterate (fun y=>c (d y)) n (c x) =
 c (iterate (fun z=>d (c z)) n x) := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp [iterate]
   rw [ih]

open Lean.Grind
variable {R:Type} [CommRing R]
theorem lorentzian_density_numerator (x e:R) :
 x*x+e*e-2*x*e=(x-e)^2 := by grind
theorem abyss_resolvent_numerator (x e:R) :
 (x+e)-e=x := by grind

-- For the Markov/Paley-Zygmund window the constants are exactly
-- a/2, 4b/a, and the positive probability 3a²/(16b).
-- Clearing denominators of the difference of lower and tail bounds:
theorem window_probability_numerator (a b:R) :
 4*a*a*b-a*a*b=3*a*a*b := by grind
theorem window_gap_margin (a b:Int) (ha:0<a) (hb:0≤b) (h:a*a≤b) :
 a*a≤8*b := by omega

-- Degree budgets for all columns used in Mη and local moment estimates.
-- The target starts with at most two emitted arcs; each completed
-- Master action adds at most two more, and the temporary slots have
-- a fixed eight-unit half-spin margin.
theorem safe_depth (n k:Nat) (h:2+2*n+8<2*k) :
 2+2*n+8+1≤2*k ∧ 2*n+2<2*k := by omega
#print axioms rectangular_power
#print axioms lorentzian_density_numerator
#print axioms abyss_resolvent_numerator
#print axioms window_probability_numerator
#print axioms safe_depth
end LQG.Geometry.QSDMasterSpectralColumns
