import LQG.SpinFoam.BivalentMacroMatchedPairNorm
/-! Keep the real maximum of the two rim dimensions at EACH K4 site.
This is the gain before any summation over true radial label values. -/
namespace LQG.SpinFoam.BivalentMacroVertexMaxNorm
open LQG.SpinFoam.BivalentMacroMatchedPairNorm

def hsMax12 (H p t q:Int):Int:=
    12*(H+t)+6*(H+max p q+max H p+max H q)

def opOne12 (H p t q:Int):Int:=
    18*H+12*q+6*(H+max H p+max p t+max H t)

/-- Twelve times the HS gain plus twelve times the op gain equals
24 times their geometric-mean exponent for the true matched pair. -/
def gainMax24 (H p t q:Int):Int:=
    hsMax12 H p t q + max (opOne12 H p t q) (opOne12 H q t p)

theorem low_middle (H t:Int) (h:t≤H) :
    50*H≤gainMax24 H H t H-cost24 H H t H := by
  unfold gainMax24 hsMax12 opOne12 cost24;omega

theorem macro_middle (H p q:Int) (hp:0≤p) (hq:0≤q) (hP:p≤H) (hQ:q≤H) :
    50*H≤gainMax24 H p H q-cost24 H p H q := by
  unfold gainMax24 hsMax12 opOne12 cost24;omega

theorem high_all (H r:Int) (h:H≤r):
    gainMax24 H r r r-independentCost24 H r r r=50*H+32*(r-H) := by
  unfold gainMax24 hsMax12 opOne12 independentCost24;omega

/-- Cleared exponent ledger: a macro rectangle costs 36/2 in the
exterior L² count; the uniform-star family costs only 1/2. The true
bivalent lower exponent is 48. Squaring the latter norm ratio gives
at least three inverse powers of J. -/
theorem physical_exponents :
    2*50-36=2*32 ∧ 2*50-1=99 ∧ 99-2*48=3 := by decide
#print axioms low_middle
#print axioms macro_middle
#print axioms high_all
end LQG.SpinFoam.BivalentMacroVertexMaxNorm
