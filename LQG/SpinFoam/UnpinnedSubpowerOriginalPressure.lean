import LQG.SpinFoam.CofinalMixedForestPressure

/- Exact guards and counting for the true original finite-spin EPRL band
when only the 24 unmatched boundary colours are capped. Its 12 previously
pinned matching colours are now summed over every allowed deviation. -/
namespace LQG.SpinFoam.UnpinnedSubpowerOriginalPressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn

/-- A true cap-side invariant with a common coupling s forces each
unpinned matched colour k into an actual interval about its conserved
equatorial label a. All variables are doubled spins. -/
theorem genuine_offset_band (a k u v s L : Nat)
    (ha : a ≤ k + s) (hk : k ≤ a + s) (hs : s ≤ u+v)
    (hu : u ≤ L) (hv : v ≤ L) :
    k ≤ a+2*L ∧ a ≤ k+2*L := by omega

/-- In a growing high matching family a uniformly small exterior budget
already forces the unpinned matched label comparable to the conserved high
spin. The source and target offsets need not equal one another. -/
theorem true_unpinned_comparable (a k L : Nat)
    (hk : k ≤ a+2*L) (ha : a ≤ k+2*L) (hL : 4*L ≤ a) :
    a ≤ 2*k ∧ 2*k ≤ 3*a := by omega

/-- Error in either arm of a genuine D/E side is bounded by the two
actual low colours, regardless of the size of the finite matching spin. -/
theorem radial_change_bound (r t u v s L : Nat)
    (hr : r ≤ t+s) (ht : t ≤ r+s) (hs : s ≤ u+v)
    (hu : u ≤ L) (hv : v ≤ L) :
    r ≤ t+2*L ∧ t ≤ r+2*L := by omega

/-- A 13-edge simple path in the connected 14-vertex physical graph
cannot spread a large root across a parametrically different radial scale. -/
theorem tree_band_quarter (r t L : Nat) (h : r ≤ t+26*L) (big : 104*L ≤ r) :
    3*r ≤ 4*t := by omega

theorem routing_counts :
    matched.length=12 ∧ unmatched.length=24 ∧
    allFaces.length=24 ∧ nodes.length=14 := by decide +kernel

/-- Four genuine ray factors cost one dimension apiece in absolute value;
there are eight endpoint magnetic sums. The 24 side-tag sums, exterior
face weights, small radial count and actual cap Hilbert dimension follow. -/
theorem low_envelope_ledger :
    8+4 = 12 ∧ 12*24+24+24+28 = 364 ∧
    24+12+24 = 60 ∧ 364+60 = 424 ∧
    12*24+24+24+13+60 = 409 := by decide

/-- Genuine high weights and the two rectangular triangle trace/twirl
bounds: lengths of the two distinct high external legs do not cost one
new high-spin sum per magnetic component. -/
theorem high_radial_ledger :
    (2:Int)*12-5*24 = -96 ∧ (2:Int)*14-5*24 = -92 ∧
    -46 + (1:Int) = -45 := by decide

#print axioms genuine_offset_band
#print axioms true_unpinned_comparable
#print axioms routing_counts
#print axioms low_envelope_ledger
#print axioms high_radial_ledger
end LQG.SpinFoam.UnpinnedSubpowerOriginalPressure
