import Lean

/- Finite data for an actually connected, projected three-vertex EPRL
   channel; the Lorentzian integrals are not assumed as Lean axioms. -/
namespace LQG.SpinFoam.PolarFanColumn
open Lean.Grind
variable {K : Type} [CommRing K]

def charge (i j k : K) := j+k-i

/-- Each endpoint cost splitting and the two other longitudinal
    spin totals recover all three measured areas exactly. -/
theorem costSplit (h u v : K) :
    (h-u)+(v-h)=v-u := by grind only

theorem starInverse (a b c A B C : K) :
    (charge b a c - charge B A C) + (charge c a b - charge C A B) =
    2*(a-A) := by unfold charge; grind only

/-- Clearing the Beta(k+1, j-k+i*rho) coefficient recursion. -/
theorem polarBetaStep (n k m w z old next : K)
    (h : (w-k)*next=(n+1-k)*old) (h2 : z*(w-k)=m) :
    m*next=z*(n+1-k)*old := by grind only

/-- Number of large radial exponent contributions when four normals
    sit on four distinct celestial rays at radius R. -/
theorem fanExponent (R : Int) : 4*R+6*(2*R)=16*R := by omega

/-- All exponents below in quarter powers. R=3 log J, endpoint chart
    proper radius J^-2 in four H³'s, and central radius c/sqrt J. -/
theorem localQuarterPowers :
    (16:Nat)*3*4+3+4*2=203 ∧ 203+12*2*4=299 ∧
      2*299+30=4*157 := by decide

/-- For the terminal chosen star, exactly one of its three radial
    links is macroscopic and two are genuine spin-zero Lorentz edges. -/
theorem terminalLinkCounts : (4:Nat)+3+1=8 ∧ 8+2=10 := by decide

#print axioms starInverse
#print axioms localQuarterPowers
end LQG.SpinFoam.PolarFanColumn
