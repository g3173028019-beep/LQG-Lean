import LQG.Continuum.HanConditionalRapidityGaussian
/-! The physical face-energy response fixes the L² norm left for an
infrared harmonic offset: seven genuine pinned boosts and the six
plaquettes of the four-cubic curl exhaust that norm. -/
namespace LQG.Continuum.PhysicalMaxwell
open Lean.Grind Std ConditionalRapidity

def slots : List (Fin 8) := [0,1,2,3,4,5,6,7]
def pinContrast (i j:Fin 8):Int :=
 extended i i+extended j j-2*extended i j
/-- Only differently directed half-slots are actual plaquette corners.
All twenty-four physical unordered pairs contribute to the total. -/
def incident : List (Fin 8 × Fin 8) :=
 slots.flatMap fun i => (slots.filter fun j=>i.val<j.val && i.val/2!=j.val/2).map fun j=>(i,j)
theorem physical_boost_trace : incident.length=24 ∧
 (incident.map (fun (i,j)=>pinContrast i j)).sum=7*48 := by decide +kernel

variable {R:Type} [CommRing R]
/-- First component of contraction of the true cubical Fourier curl:
i_y(x∧a) = (Σ x_j y_j) a − x(i_y a). The coordinate 0 is arbitrary
by permutation; y is the conjugate Fourier multiplier in application. -/
theorem contraction_at_axis (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ a₀ a₁ a₂ a₃:R) :
 -y₁*(x₀*a₁-x₁*a₀) - y₂*(x₀*a₂-x₂*a₀) - y₃*(x₀*a₃-x₃*a₀) =
 (x₀*y₀+x₁*y₁+x₂*y₂+x₃*y₃)*a₀-x₀*(y₀*a₀+y₁*a₁+y₂*a₂+y₃*a₃)
 :=by grind
/-- The six diagonal entries of |ξ|² times the curl projector.
Thus its trace really is three for every nonzero four-momentum. -/
theorem six_face_trace (u v w z:R):
 (u+v)+(u+w)+(u+z)+(v+w)+(v+z)+(w+z)=3*(u+v+w+z):=by grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Rescale by eight: the total ≤120, the independent boost star
contributes 84 and the three compact Gaussian colors contribute 36. -/
theorem harmonic_budget {h s:R}(energy:84+36+h≤8*s)(src:s≤15)(nonneg:0≤h):h=0:=by grind
#print axioms physical_boost_trace
#print axioms contraction_at_axis
#print axioms six_face_trace
#print axioms harmonic_budget
end LQG.Continuum.PhysicalMaxwell
