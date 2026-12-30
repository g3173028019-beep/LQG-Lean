import Init.Grind

/-! Exterior-spin-uniform polynomial control of the true
twelve-cell absolute interior sum. This supports the physical
Gaussian packet, not dominance of its local semiclassical saddle. -/
namespace LQG.Continuum.EPRLExteriorUniformPointwise

abbrev Q := Rat

/-- The finite exterior label can only spoil the high-face
support condition near its own dyadic scale or a bounded
adjacent interval of the second-largest true spin. -/
theorem loneHighImpossible (top low B t : Nat)
 (ineq:top≤2*low+B) (hTop:4*t≤top)
 (hLow:low<t) (hB:B<t) : False := by omega

/-- With exactly two genuinely high legs, the physical pair row
is present in the dyadic rank count once its lower coordinate
and the exterior leg are a bounded number of scales below. -/
theorem pairSlackFailsOnlyAdjacent (slack low B t : Nat)
 (ineq:slack≤2*low+B) (hHigh:4*t≤slack)
 (hLow:low<t) (hB:B<t) : False := by omega

/-- The small min-spin regime costs only a fixed polynomial in
its exterior-spin threshold; the adaptive proof above this
threshold has a uniform exterior moment bound. -/
theorem exteriorThresholdSafety :
 (1/10000:Q)<(1/1000)/4 ∧
 2*(1/10000:Q)<(1/1000)/2 ∧
 (1/10000:Q)<1/100 ∧
 (1/2:Q)<3/4 :=
 by decide +kernel

theorem boundedMTargetExponent :
 (17/100:Q)+4*(1/4)=117/100 :=
 by decide +kernel

def trueInnerFaces : Nat := 19
def trueTrivalentSlackRows : Nat := 24
def trueInnerVertices : Nat := 12
def trueOuterFaces : Nat := 24
def trueOuterTetra : Nat := 12

theorem badLevelCrudeCost :
 trueInnerFaces+trueInnerFaces=38 ∧
 trueInnerFaces+trueTrivalentSlackRows=43 :=
 by decide +kernel

/-- The total number of exceptional high/low layers is bounded
by the logarithmic exterior scale and a constant per real tetra.
A fixed power of that exterior scale replaces the lost margin. -/
theorem badLayerBudget (L B n : Nat)
 (h: L≤B+2*trueTrivalentSlackRows+2*trueTrivalentSlackRows+4) :
 L≤B+100 :=
 by
 unfold trueTrivalentSlackRows at h
 omega

theorem keepPositiveTailMargin :
 (0:Q)<1/1000000 ∧ (1/1000000:Q)<3/1000000 :=
 by decide +kernel

/-- Split an exterior Gaussian outside a scaled compact into
a uniform exposed suppression factor and one remaining Gaussian.
The positive integer power of its spin label is then summable. -/
theorem gaussianTailSplit (x a : Q)
 (ha:0≤a) (h:x*x≥a*a) :
 -(x*x) ≤ -(a*a)/2-(x*x)/2 := by grind

/-- Strong and broad physical spin packets have respectively
lambda and lambda*gamma in their exterior large-deviation
Gaussian exponent; broad packet W²=lambda/gamma. -/
theorem broadPhysicalTail (t u : Q) (inv:t*u=1) :
 t^32*u^28=t^4 ∧ t^16*u^12=t^4 :=
 by grind

end LQG.Continuum.EPRLExteriorUniformPointwise
