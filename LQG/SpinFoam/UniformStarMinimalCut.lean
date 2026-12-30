import LQG.SpinFoam.OneRingSeamRadialThreshold

/-! Exact minimal shared radial cost on the genuine uniform 36-colour
middle-star cap. All variables in the support lemmas are doubled
physical spin labels. The original noncompact near-threshold
suppression is analyzed separately. -/
namespace LQG.SpinFoam.UniformStarMinimalCut
open LQG.SpinFoam.OneRingSeamRadialThreshold

/-- One of the two true three-vertex seam arms. -/
theorem arm (b m x y : Int) (hx:tri m x b) (hy:tri m y b) :
    let e:=m+x+y-b
    0≤e ∧ x≤e ∧ y≤e ∧ b-e≤m ∧ m≤b+e := by
  unfold tri at hx hy
  omega

/-- All six shared physical radials. No internal color or tag
selection is implicit in the necessary support estimate. -/
theorem six_budget (b p q x y z w:Int)
    (a:tri p x b) (c:tri p y b) (d:tri q z b) (f:tri q w b) :
    let e:=p+q+x+y+z+w-2*b
    0≤e ∧ x≤e ∧ y≤e ∧ z≤e ∧ w≤e ∧ b-e≤p ∧ p≤b+e ∧ b-e≤q ∧ q≤b+e := by
  unfold tri at a c d f
  omega

theorem unique (b p q x y z w:Int)
    (a:tri p x b) (c:tri p y b) (d:tri q z b) (f:tri q w b)
    (h:p+q+x+y+z+w=2*b) : p=b ∧ q=b ∧ x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  unfold tri at a c d f
  omega

/-- All six shared radii have the same parity in the actual connected
nonmatched graph when the external physical b is integer. -/
theorem even_budget (p q x y z w:Int)
    (h1:p%2=q%2) (h2:p%2=x%2) (h3:p%2=y%2) (h4:p%2=z%2) (h5:p%2=w%2) :
    (p+q+x+y+z+w)%2=0 := by omega

theorem positive_gap (b R:Int) (h:2*b<R) (hp:R%2=0) : 2*b+2≤R := by omega

/-- The next kinematical layer has one extra undoubled spin at the
real vertex 7; do not assert nonzero integrated amplitude there. -/
theorem next_triangle (b:Int) (hb:2≤b) : tri b 2 b := by
  unfold tri; omega

#print axioms arm
#print axioms six_budget
#print axioms unique
#print axioms even_budget
#print axioms positive_gap
end LQG.SpinFoam.UniformStarMinimalCut
