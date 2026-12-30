import LQG.Phenomenology.HorizonThermalVolumeEcho
/-! Physical Gaussian closure reduction for unequal local Wilson filters.
Existing horizon orientation convention is reused rather than a new
bare triple. The finite no-signalling and two-triangle sum identities
are the algebraic pieces of the separately justified physical trace. -/
namespace LQG.Phenomenology.HorizonLocalWilsonFilters
open Std Lean.Grind
open LQG.Phenomenology.HorizonThermalVolumeEcho
variable {R : Type} [CommRing R]
def times (a:R) (s:V R):V R:=(a*s.1,a*s.2.1,a*s.2.2)
theorem asymmetric_modes (a b:R) (s u w:V R) :
    tri (plus (times a s) u) (minus (times (1-a) s) u)
      (minus w (times b s)) = -(tri s u w) := by
  dsimp [tri,plus,minus,times];grind
theorem selected_and_forgotten (p x:R):p*x+(1-p)*x=x := by grind

def sum (xs:List R):R := match xs with | [] => 0 | x::v => x+sum v
def pairRows (v w:List R):R := match v with
    | [] => 0
    | x::u => x*sum w+pairRows u w
/-- Each exterior echo edge has a left triangle and right triangle;
its squared trace factorizes after summing independent filtered
internal multiplicities. -/
theorem edge_factor (v w:List R) : pairRows v w=sum v * sum w := by
  induction v with
  | nil => dsimp [pairRows,sum];grind
  | cons a v ih => dsimp [pairRows,sum];grind
theorem same_seam (t d:R) : (t-d)+(t+d)=2*t := by grind
theorem changed_echo (t d:R) : (t-d)*(t+d)*(t-d)*(t+d)=(t^2-d^2)^2 := by grind
end LQG.Phenomenology.HorizonLocalWilsonFilters
#print axioms LQG.Phenomenology.HorizonLocalWilsonFilters.asymmetric_modes
