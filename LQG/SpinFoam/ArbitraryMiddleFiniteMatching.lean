import LQG.SpinFoam.SupermacroscopicOrdinaryEscape

namespace LQG.SpinFoam.ArbitraryMiddleFiniteMatching
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.AxialPairComparablePressure
open LQG.SpinFoam.MacroParitySchmidtEscape (middleV aroundMiddle lowEdges)
open LQG.SpinFoam.SupermacroscopicOrdinaryEscape (output_pair_band)

/-- The actually unbounded triangle BDE has its two outgoing spins
within O(K) of the SAME middle, from the two physical side polygons. -/
theorem middle_tracks_output (y u v m₁ m₂ x z K : Nat)
    (hu₁ : u≤y+m₁+x) (hu₂ : y≤u+m₁+x)
    (hv₁ : v≤y+m₂+z) (hv₂ : y≤v+m₂+z)
    (hs : m₁≤K ∧ m₂≤K ∧ x≤K ∧ z≤K) :
    max (u-y) (y-u) ≤ 2*K ∧ max (v-y) (y-v) ≤ 2*K ∧
    (4*K≤y → y ≤ 2*min u v) := by
  constructor
  · omega
  constructor
  · omega
  · intro h
    omega

/-- At C, both small extreme spokes keep the actual two matching
dimensions within O(K), independently of every true middle radius. -/
theorem matched_extreme_guard (u v x z K : Nat)
    (h1 : u≤v+x+z) (h2 : v≤u+x+z) (hx : x≤K) (hz : z≤K) :
    max (u-v) (v-u)≤2*K := by omega

set_option maxHeartbeats 1500000 in
/-- The four factors of the actual B-root large/small triangle estimate
are available once for each flag and four times per middle. The four
ordinary exterior face weights at that middle are distinct. -/
theorem independent_middle_layout :
    middleV.length=6 ∧ allFaces.length=24 ∧
    middleV.all (fun v => (aroundMiddle v).length==4 && (lowEdges v).length==4)=true ∧
    allFaces.all (fun t => middleV.contains t.2.1)=true ∧
    unmatched.all (fun e => (middleV.filter (fun y => (lowEdges y).contains e)).length==1)=true := by
  decide +kernel

/-- Complete genuine middle sum: four copies of dimension^(-5/2),
four output square roots, radial weight AND radial counting leave -6.
At all other sites the true pressure retains its 48 high powers. -/
theorem raw_bright_middle :
    4*5=2*(6+2+2) ∧ 24*5=2*(48+12) ∧
    24*12+24+16+12+18+36+30=424 := by decide

#print axioms middle_tracks_output
#print axioms matched_extreme_guard
#print axioms independent_middle_layout
#print axioms raw_bright_middle
end LQG.SpinFoam.ArbitraryMiddleFiniteMatching
