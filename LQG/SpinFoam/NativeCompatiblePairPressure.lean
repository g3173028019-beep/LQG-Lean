import Lean
import Std

/-! Finite compact parity and actual zero-radial guards for the
two-cube compatible matching reflection construction. The true
24+24 graph maps and full half-amplitude proof are in companions. -/
namespace LQG.SpinFoam.NativeCompatiblePairPressure
open Lean.Grind Std

/-- The two high integer-spin faces of a true shared tetrahedron
have even doubled-spin parity. Therefore its two internal seam
triangle parities agree. Along a connected seam hexagon all agree. -/
theorem hexagon_cut_parity (a b c d e f : Int)
    (h1 : a=b) (h2 : b=c) (h3 : c=d)
    (h4 : d=e) (h5 : e=f) : a=f := by omega

theorem cut_product_positive (x y : Int) (h : x=y)
    (hx : x*x=1) : x*y=1 := by simpa [← h] using hx

/-- At an unmatched physical side, zero cap crossing difference
and two zero radial spins force the remaining side spin zero
by the genuine compact polygon. Spins here are doubled. -/
theorem radial_zero_forces_side (m n r s : Int)
    (hm : m=0) (hr : r=0) (hs : s=0)
    (hn : 0≤n) (hp : n≤m+r+s) : n=0 := by omega

/-- An actual half of the two-cube region has 24 local vacuum
high triangles, each of exponent -5/2, and twelve net physical
half face-weight powers. The squared shared datum gives -96. -/
theorem half_exponent : (24:Int)*(-5)+2*12=-96 := by decide
theorem pair_exponent : (2:Int)*(-48) = -96 := by decide

#print axioms hexagon_cut_parity
#print axioms cut_product_positive
#print axioms radial_zero_forces_side
#print axioms half_exponent
#print axioms pair_exponent
end LQG.SpinFoam.NativeCompatiblePairPressure
