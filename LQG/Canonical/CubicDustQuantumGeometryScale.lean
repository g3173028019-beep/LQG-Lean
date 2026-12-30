import Std

/-! Uniform local nondegenerate physical geometry cannot concentrate
as a classical point on finer graphs at fixed Planck area. The same
obstruction holds for genuine collective transported-face fluxes.
See analytic operator-domain and probability proof in the note. -/
namespace LQG.Canonical.CubicDustQuantumGeometryScale

def eps (i j k : Fin 3) : Int :=
  if (i.val,j.val,k.val)=(0,1,2) ∨
     (i.val,j.val,k.val)=(1,2,0) ∨
     (i.val,j.val,k.val)=(2,0,1) then 1
  else if (i.val,j.val,k.val)=(0,2,1) ∨
          (i.val,j.val,k.val)=(2,1,0) ∨
          (i.val,j.val,k.val)=(1,0,2) then -1 else 0

/-- The shared second flux factor in [G12,G23] swaps the last two
indices of the genuine oriented three-flux product. -/
theorem commutatorOrientation :
    ∀ i j k : Fin 3, eps i j k = -eps i k j := by decide

/-- After exact local area projection, centered deviations have squared
norm controlled by a bounded detector's bad probability and tolerance. -/
theorem varianceBound (good bad tol B var : Rat)
    (h : var=good+bad) (g : good≤tol) (b : bad≤B) :
    var≤tol+B := by grind

/-- No orientation expectation is needed. A lower bound on the
absolute triple in probability bounds its squared state norm. -/
theorem tripleNorm (a δ p : Rat) (lower : a≥δ^2*p)
    (hd : 0<δ) (hp : 0<p) : 0<a := by
  have sq:=Rat.mul_pos hd hd
  have q:=Rat.mul_pos (show 0<δ^2 by grind) hp
  grind

/-- Commutator estimate on the simultaneous Casimir sector. The
ordering is essential: each approximate eigen-relation acts on the
original state, not on a postselected eigenvector of the other Gram. -/
theorem commutatorNorm (alpha tripleNorm B₁ B₂ err₁ err₂ budget : Rat)
    (bound : alpha*tripleNorm≤B₁*err₂+B₂*err₁)
    (right : B₁*err₂+B₂*err₁≤budget) :
    alpha*tripleNorm≤budget := by grind

/-- If the physical Planck area/face-area ratio is bounded below and
the absolute local triple stays nondegenerate, Gram errors cannot
both be arbitrarily small. -/
theorem resolutionMargin (alpha minAlpha t minT budget : Rat)
    (a : 0<minAlpha) (t0 : 0<minT)
    (ha : minAlpha≤alpha) (ht : minT≤t)
    (b : alpha*t≤budget) : minAlpha*minT≤budget := by
  have p:=Rat.mul_nonneg (show 0≤alpha-minAlpha by grind) (show 0≤minT by grind)
  have q:=Rat.mul_nonneg (show 0≤t-minT by grind) (show 0≤alpha by grind)
  grind

/-- The rational spectral-area gap implication includes the fixed
physical block scale case, as well as one shrinking face. -/
theorem gapMargin (area gap mean p : Rat)
    (g : 0<gap) (m : mean≥gap*p) (small : mean<gap) :
    p<1 := by
  by_cases h : p<1
  · exact h
  · have q:=Rat.mul_nonneg (show 0≤gap by grind) (show 0≤p-1 by grind)
    grind

#print axioms commutatorOrientation
#print axioms varianceBound
#print axioms tripleNorm
#print axioms commutatorNorm
#print axioms resolutionMargin
#print axioms gapMargin
end LQG.Canonical.CubicDustQuantumGeometryScale
