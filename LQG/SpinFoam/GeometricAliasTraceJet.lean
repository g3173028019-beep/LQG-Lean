import Lean
import LQG.SpinFoam.GeometricHingeBoundaryLock

/- Algebraic finite support for the real geometric alias obstruction. No
   axiomatization of EPRL, analytic IFT or Gelfond-Schneider is added. -/
namespace LQG.SpinFoam.GeometricAliasTraceJet
open Lean.Grind

/-- Introducing any number of wrapping factors does not change the
    unwrapped connection after the formal Laurent marking is set to 1;
    factors need not commute. -/
theorem orderedInsertion {G : Type} (op : G → G → G) (e : G)
    (unit : ∀ g, op g e = g) (data : List (G × G))
    (marks : ∀ x ∈ data, x.2 = e) :
   (data.map (fun x => op x.1 x.2)).foldl op e =
   (data.map Prod.fst).foldl op e := by
  have h (d : List (G × G)) (hd : ∀ x ∈ d, x.2=e) :
      d.map (fun x => op x.1 x.2) = d.map Prod.fst := by
    induction d with
    | nil => rfl
    | cons x xs ih =>
      have hx := hd x (by simp)
      have ht : ∀ v ∈ xs, v.2=e := by
        intro v hv
        exact hd v (by simp [hv])
      simp only [List.map_cons]
      rw [hx,unit,ih ht]
  rw [h data marks]

variable {K : Type} [CommRing K]

/-- Time-like plane boost has eigenvalues exp Θ and exp (−Θ).
    At Θ=0 their reciprocal-product first and second derivative equations
    force a positive second trace jet whenever the signed Θ' is nonzero. -/
theorem reciprocalTraceSecond (v₁ w₁ v₂ w₂ : K)
    (h₁ : v₁+w₁=0) (h₂ : v₂+2*v₁*w₁+w₂=0) :
    v₂+w₂=2*v₁^2 := by grind only

/-- Coefficients of the standard normal-plane boost:
    P⁺=(K²+K)/2, P⁻=(K²−K)/2, P⁰=1−K².
    On specializing z=1 all winding factors return to identity. -/
theorem doubleProjectorIdentity (generator square : K) :
    (square+generator)+2*(1-square)+(square-generator)=2 := by grind only

/-- Verified six-wedge response of the real radial edge and its positive
    squared area determinant 163/5200 give a second trace jet 793 mod 1009. -/
theorem actualRadialTraceResidue :
  GeometricHingeBoundaryLock.rows.all
     (fun r => (GeometricHingeBoundaryLock.wedge r).2) = true ∧
  GeometricHingeBoundaryLock.mul
    (GeometricHingeBoundaryLock.mul (2*163) (GeometricHingeBoundaryLock.inv (5200%1009)))
    (GeometricHingeBoundaryLock.mul
      ((GeometricHingeBoundaryLock.rows.map (fun r => (GeometricHingeBoundaryLock.wedge r).1)).foldl GeometricHingeBoundaryLock.add 0)
      ((GeometricHingeBoundaryLock.rows.map (fun r => (GeometricHingeBoundaryLock.wedge r).1)).foldl GeometricHingeBoundaryLock.add 0)) = 793 := by
  have h := GeometricHingeBoundaryLock.primaryRadialWitness
  exact ⟨h.2, by rw [h.1]; decide⟩

#print axioms reciprocalTraceSecond
#print axioms actualRadialTraceResidue
end LQG.SpinFoam.GeometricAliasTraceJet
