import LQG.Canonical.BoundedKrylovPhysicalKernel

/-! Scalar finite completion and positive lower atom arithmetic.
The actual bounded-block Riesz/resolvent and threshold integral proof
is in canonical-dust-true-finite-volume-atom-schur.md. -/
namespace LQG.Canonical.CubicDustFiniteVolumeAtomSchur

/-- Exact completed square in one finite spectral coordinate. -/
theorem shortedSquare (a c d v w u s : Rat)
    (hu : c=d*u) (hs : a=s+u^2) :
    a*v^2+2*c*v*w+d^2*w^2
      = s*v^2+(d*w+u*v)^2 := by grind

/-- A true completed nonnegative form can vanish only if both
the shorted and complementary terms vanish. -/
theorem zeroCompletion (s t : Rat)
    (hs : 0≤s) (ht : 0≤t) (h : s+t=0) :
    s=0 ∧ t=0 := by grind

/-- The true bounded-complement finite trial supplies the required
linear shifted Schur slope. -/
theorem finiteTrialSlope (S q ε M2 L : Rat)
    (h : S≤q+ε*M2) (hq : q≤L*ε) :
    S≤(L+M2)*ε := by grind

/-- Cauchy bound for the projection onto one actual normalized
point-kernel direction. Clear the exact positive norm. -/
theorem atomLower (overlap norm2 atom : Rat)
    (h : overlap^2≤norm2*atom) (hn : 0<norm2)
    (ho : overlap=1) :
    1≤norm2*atom := by grind

/-- A uniform Schur slope and the direct inverse CS inequality
produce a STRICTLY positive atomic lower mass, not just an upper. -/
theorem reciprocalSlope (ε S L A : Rat)
    (he : 0<ε) (hS : S≤L*ε)
    (hA : 0≤A) (hInv : ε≤A*(S+ε)) :
    1≤A*(L+1) := by
  have hm:=Rat.mul_le_mul_of_nonneg_left hS hA
  have h1 : ε*1≤ε*(A*(L+1)) := by grind
  exact Rat.le_of_mul_le_mul_left h1 he

/-- Strictly positive complementary threshold moment and the
shorted zero intercept are different conditions; this exact
nonnegative split pays the linear slope when both hold. -/
theorem slopeBudget (ε short moment L : Rat)
    (he : 0≤ε) (hz : short=0) (hm : moment≤L) :
    short+ε*moment≤ε*L := by
  have h:=Rat.mul_le_mul_of_nonneg_left hm he
  grind

#print axioms shortedSquare
#print axioms zeroCompletion
#print axioms finiteTrialSlope
#print axioms atomLower
#print axioms reciprocalSlope
#print axioms slopeBudget

end LQG.Canonical.CubicDustFiniteVolumeAtomSchur
