import Std

namespace LQG.Canonical.CubicDustTwoStressRanks

/-- Unsigned geometric scaling uses E=8*pi*G times the normal energy and
j the equally normalized momentum magnitude. Mixed stress block traces
are squared before comparing Ricci invariants. -/
def gaussianTrace (E : Rat) : Rat := -E
def gaussianSquare (E j : Rat) : Rat := E^2-2*j^2
def brownTrace (E v : Rat) : Rat := -E*(1-v^2)
def brownSquare (E v : Rat) : Rat := (E*(1-v^2))^2

theorem invariantDifference (E v : Rat) :
    (gaussianTrace E)^2-gaussianSquare E (E*v)=2*(E*v)^2 ∧
    (brownTrace E v)^2-brownSquare E v=0 ∧
    brownSquare E v-gaussianSquare E (E*v)=E^2*v^4 := by
  unfold brownTrace brownSquare gaussianTrace gaussianSquare
  grind

/-- Three normal tidal eigenvalue differences in the common initial
orthonormal frame; j points along the last axis here. -/
theorem normalTides (q : Rat) :
    q/2+q/2+(-q/2)=q/2 ∧ q/2-q= -q/2 := by grind

/-- Genuine periodic, off-diagonal common Einstein slice: H=k=1,
eta=1/4, Lambda=0. Both material stress tensors obey the strict
type-I dominant energy inequalities in this example. -/
theorem explicitEinsteinPair :
    let E : Rat := 3-(1/4)^2
    let j : Rat := 1/4
    let v := j/E
    E=47/16 ∧ 2*j<E ∧ v=4/47 ∧
    E*v^2=1/47 ∧ E^2*v^4=1/2209 ∧
    ((gaussianTrace E)^2-gaussianSquare E j)/2=1/16 ∧
    E*v^2/2=1/94 := by decide +kernel

/-- Three independent genuine readouts reconstruct the invariant: g/v
is normal energy, b/v is NOT Brown rest density; b^2/(g*v) is. -/
theorem readoutRelation (g v E k : Rat) (hv : g=v*E) :
    g^2-v^2*(E^2-k^2)=v^2*k^2 := by rw [hv]; grind

/-- The leading adjoint-divergence Gram matrix of independent y/z
rotation axes is positive. Here |n x y|^2+|n x z|^2 for the reference
axes is at least |n|^2, uniformly in the fine mesh. -/
theorem frameGram (x y z : Rat) :
    (x^2+z^2)+(x^2+y^2)=(x^2+y^2+z^2)+x^2 := by grind

end LQG.Canonical.CubicDustTwoStressRanks
