import Std.Tactic
/-! Local dyadic exponents, multiplied by 24, for the original
bivalent-to-macro physical vertex. Both nonmatched sides trivalent;
only the outgoing and genuine matched side tag indices are free. -/
namespace LQG.SpinFoam.BivalentMacroMatchedPairNorm

def hs24 (H p t q:Int):Int:=48*H+12*(p+q)+24*t

def op24 (H p t q:Int):Int:=60*H+12*(p+q+t+max p q)

/-- Geometric mean of the actual paired-cell HS and op bounds. -/
def gain24 (H p t q:Int):Int:=54*H+12*(p+q)+18*t+6*max p q

theorem average_gain (H p t q:Int): 2*gain24 H p t q=hs24 H p t q+op24 H p t q := by
  unfold gain24 hs24 op24;omega

/-- True shell count, not independent labels at all vertices. Low
radials are enumerated first; a high neighbor has at most the small
actual SU2 interval width. Divide the weight and count by real degree. -/
def cost24 (H p t q:Int):Int:=
  24*H+4*(p+q)+6*t+4*min p t+4*min q t+6*min (min p q) t

theorem low_middle (H t:Int) (h:t≤H) :
    50*H≤gain24 H H t H-cost24 H H t H := by
  unfold gain24 cost24;omega

theorem macro_middle (H p q:Int) (hp:0≤p) (hq:0≤q) (hP:p≤H) (hQ:q≤H) :
    42*H≤gain24 H p H q-cost24 H p H q := by
  unfold gain24 cost24;omega

/-- In the unbounded high common hierarchy independent label counts
already suffice to give additional geometric summability. -/
def independentCost24 (H p t q:Int):Int:=24*H+8*(p+q)+12*t

theorem high_all (H r:Int):
    gain24 H r r r-independentCost24 H r r r=50*H+20*(r-H) := by
  unfold gain24 independentCost24;omega

/-- Exact low-neighbor triangle count interval before dyadic rounding.
The new macro color b fixes the high radial within m of b. -/
theorem high_interval (b m x:Int) (h1:b≤x+m) (h2:x≤b+m) :
    b-m≤x ∧ x≤b+m := by omega

#print axioms average_gain
#print axioms low_middle
#print axioms macro_middle
#print axioms high_all
end LQG.SpinFoam.BivalentMacroMatchedPairNorm
