import Std

namespace LQG.Canonical.CubicDustLTBQuantumReadout

structure Gram where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  yz : Rat
  zx : Rat
  deriving DecidableEq

/-- The six physical packets use gauge-invariant squared angular momenta
along the three fine faces and the three pairwise sums at their common
vertex. All axes are kept; a diagonal-only detector misses shear. -/
def six (g : Gram) : Gram :=
  ⟨g.xx,g.yy,g.zz,g.xx+g.yy+2*g.xy,g.yy+g.zz+2*g.yz,
    g.zz+g.xx+2*g.zx⟩

def recover (m : Gram) : Gram :=
  ⟨m.xx,m.yy,m.zz,(m.xy-m.xx-m.yy)/2,(m.yz-m.yy-m.zz)/2,
    (m.zx-m.zz-m.xx)/2⟩

theorem recoverAll (g : Gram) : recover (six g) = g := by
  cases g
  simp only [recover, six, Gram.mk.injEq]
  grind

/-- Measured Q=det(g)g⁻¹, so its three relative rates in the
instantaneous expansion eigenframe are 2(k_j+k_k). The trace-free norm
of the reconstructed Gram velocity gives exactly half the contraction
of the material shear, not the trace of K or an area variance. -/
theorem shearFromDualGram (k₁ k₂ k₃ : Rat) :
    let b₁ := 2*(k₂+k₃)
    let b₂ := 2*(k₃+k₁)
    let b₃ := 2*(k₁+k₂)
    ((b₁*b₁+b₂*b₂+b₃*b₃)-(b₁+b₂+b₃)^2/3)/8 =
      ((k₁*k₁+k₂*k₂+k₃*k₃)-(k₁+k₂+k₃)^2/3)/2 := by
  dsimp
  grind

/-- Two distinct isotropic endpoint Grams need not have the same
volume, but the trace-free dual Gram finite difference vanishes exactly
for ANY elapsed time, before sending the sampling window to zero. -/
theorem isotropicMotion (v : Rat) :
    3*v*v-(v+v+v)^2/3=0 := by grind

/-- Endpoint scalar errors bounded by e give off-diagonal recovery error
at most 3e/2 per time. This precedes the actual time differentiation. -/
theorem signedPairError (both x y e : Rat)
    (h₁ : -e≤both ∧ both≤e) (h₂ : -e≤x ∧ x≤e)
    (h₃ : -e≤y ∧ y≤e) :
    -(3*e/2)≤(both-x-y)/2 ∧ (both-x-y)/2≤3*e/2 := by grind

end LQG.Canonical.CubicDustLTBQuantumReadout
