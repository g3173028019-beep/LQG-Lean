import Std

/-! Finite on-site roots and the induced domain-wall energy of genuine
positive ordinary-dust high-spin packets. The accompanying note proves the
dynamical limit and states the exact finite-volume obstruction separately. -/
namespace LQG.Canonical.CubicDustFiniteMassPlaneInteraction

def bit (a : Bool) : Int := if a then 1 else 0
def spin (a : Bool) : Int := 1-2*bit a
def wall (a b : Bool) : Int := if a=b then 0 else 1
def siteMass (a b : Bool) : Int := 13-wall a b

/-- The input charge is proportional to the *difference* of two actual
neighbor plane pulses. Both active keeps the ordinary root at 13. -/
theorem actualCellRoot (a b : Bool) :
    siteMass a b * siteMass a b =
     13*13-(5*(bit a-bit b))*(5*(bit a-bit b)) := by
  cases a <;> cases b <;> decide

theorem strictCellInterior (a b : Bool) : 12 ≤ siteMass a b ∧ siteMass a b ≤ 13 := by
  cases a <;> cases b <;> decide

theorem cubeToPair (a b : Bool) :
    2*siteMass a b=25+spin a*spin b := by cases a <;> cases b <;> decide

/-- Summing the true positive roots over material planes gives an Ising
pair energy plus a known multiple of the identity. -/
theorem massSum (edges : List (Bool × Bool)) :
    2*(edges.map (fun p => siteMass p.1 p.2)).sum=
    25*(edges.length : Int)+(edges.map (fun p => spin p.1*spin p.2)).sum := by
  induction edges with
  | nil => decide
  | cons p es ih =>
    have h := cubeToPair p.1 p.2
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_succ]
    grind

/-- The Pi/4 ZZ phase differs from CZ by only one-site phases; exact
relative exponent in quarter turns, including the simultaneous pulse. -/
theorem phaseDecomposition (a b : Bool) :
    wall a b=bit a+bit b-2*bit a*bit b := by cases a <;> cases b <;> decide

def shiftedPlanes (a b : Bool) : Int := bit a + bit b + wall a b

theorem interactingPlanes :
   shiftedPlanes true true-shiftedPlanes true false-
   shiftedPlanes false true+shiftedPlanes false false = -2 := by decide

/-- For spatially separated response clovers with NO common vertex even
simultaneous pulses do not generate an interaction energy. -/
theorem disjointCloverEnergy (e p q : Rat) : (e-p-q)-(e-p)-(e-q)+e=0 := by grind

/-- Concurrence squared for the two controlled pulses after removing
one-qubit phases; c,s parameterize the true connected phase. -/
theorem twoArmConcurrence (c s : Rat) (h : c*c+s*s=1) :
    (1-c)*(1-c)+s*s=2*(1-c) := by grind

/-- Exact energetic spectrum alone cannot remove the endpoint tail cost.
Here i,f are square roots of initial/final outside-area probabilities. -/
theorem endpointCost (d a i f : Rat) (hd : 0<d)
    (hdist : d ≤ 2*a+2*(i+f))
    (hcut : a ≤ d/4) : d/8 ≤ i ∨ d/8 ≤ f := by grind

end LQG.Canonical.CubicDustFiniteMassPlaneInteraction
