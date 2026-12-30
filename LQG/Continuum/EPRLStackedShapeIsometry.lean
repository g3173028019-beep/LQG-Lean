import LQG.Continuum.EPRLInteriorApexFreeSeamSector
import LQG.Continuum.EPRLGeneratedMetricBell

/-! True boundary 1→4 stellar moves in a stacked four-ball. Native inner
tetrahedra are resolved, but no triangle is silently declared an inner
half-spin sector. The four coarse boundary faces stay unsubdivided. -/
namespace LQG.Continuum.EPRLStackedShapeIsometry
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLNativeTetraBoundaryControl
open LQG.Continuum.EPRLGeneratedMetricBell (dichotomy)

def stacked : List Cell := [[0,1,2,3,4],[0,1,2,4,5],[0,1,4,5,6]]
def incoming : Cell := [0,1,2,3]
def outPatch := (outerT stacked).erase incoming
def outerTriangle := (allSub outPatch 3).filter fun f=>incident outPatch f==1
theorem nativeRefinement :
    (innerT stacked).length=2 ∧ (innerSub stacked 3).isEmpty=true ∧
    (outerT stacked).length=11 ∧ outPatch.length=10 ∧
    outerTriangle.length=4 ∧ outerTriangle.all (subs incoming 3).contains=true := by decide +kernel

def patchCount : Nat → Nat | 0 => 1 | n+1 => patchCount n+3
theorem realPatchCount (n : Nat) : patchCount n=3*n+1 := by
  induction n with
  | zero => rfl
  | succ k h => simp [patchCount,h]; omega

/-- In the actual nonorthonormal two-dimer coordinates, a traceless
single-site effect invariant under the marked edge's reflection must
be a scalar multiple of that physical length dichotomy. -/
theorem reflectedReadout (x : M)
    (h : mm x (dichotomy p₀)=mm (dichotomy p₀) x) (t : trace x=0) :
    x=smul x.a (dichotomy p₀) := by
  cases x with
  | mk a b c d =>
    have h₁ := congrArg M.a h
    have h₂ := congrArg M.b h
    simp [mm,dichotomy,p₀,I,smul,add,trace] at h₁ h₂ t ⊢
    grind

theorem lengthContraction (mu k : Rat)
    (hm : (mu-15)^2≤45/2) (hk : k=1-mu/15) :
    k^2 ≤ 1/10 := by
  have he : 225*k^2=(mu-15)^2 := by rw [hk]; grind
  have h225 : 225*k^2 ≤ (45/2 : Rat) := he ▸ hm
  have pos : 0 ≤ (1/225 : Rat) := by decide +kernel
  calc k^2 = (1/225 : Rat)*(225*k^2) := by grind
       _ ≤ (1/225 : Rat)*(45/2) := Rat.mul_le_mul_of_nonneg_left h225 pos
       _ = 1/10 := by decide +kernel

end LQG.Continuum.EPRLStackedShapeIsometry
