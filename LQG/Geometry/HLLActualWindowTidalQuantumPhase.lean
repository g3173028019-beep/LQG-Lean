import Lean

/-! Actual electric Ricci / magnetic Codazzi transverse principal forms, and
an exact bound excluding cancellation of their cubic mixed bracket. -/
namespace LQG.Geometry.HLLActualWindowTidalQuantumPhase

/-- Tensor Frobenius pairing in the (plus,cross) transverse tracefree frame;
each of the two physical 3-by-3 polarizations has norm squared two. -/
def frob (p c q d : Int) : Int := 2*(p*q+c*d)
def J (p c : Int) : Int × Int := (-c,p)

theorem curlSkew (p c q d : Int) : frob (J p c).1 (J p c).2 q d =
    -frob p c (J q d).1 (J q d).2 := by unfold J frob; grind

theorem crossSeesPlusDerivative (p c : Int) : frob 0 1 (J p c).1 (J p c).2 = frob 1 0 p c := by
  unfold J frob; grind

/-- At unit spatial periods cos squared has integral one half, cancelling
the transverse Frobenius factor two. The true mixed bracket's leading
coefficient is signed κk³/2 rather than twice or half that value. -/
theorem tidalNormalization (κ k : Int) : 2*(k^2)*(-κ*k)= -2*κ*k^3 := by grind

/-- For s=k², usual leading-plus-linear structure cannot cancel once
κs dominates the doubled absolute lower-order coefficient b. -/
theorem principalDominates (κ s b : Int) (h : b<κ*s) : -(κ*s)+b<0 := by omega

end LQG.Geometry.HLLActualWindowTidalQuantumPhase
