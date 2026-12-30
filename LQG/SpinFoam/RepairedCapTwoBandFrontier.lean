import LQG.SpinFoam.OneRingSeamRadialThreshold
/-! Two consecutive genuine bands, no boundary measurement inserted. Compact
Gauss selection rules only. `u,v,x,y,p,q,t` are doubled half-spin labels. -/
namespace LQG.SpinFoam.RepairedCapTwoBandFrontier
open LQG.SpinFoam.OneRingSeamRadialThreshold

/-- Existence of one physical compact invariant in the stated pairing. -/
def four (a b c d : Int) : Prop := ∃ l:Int, tri a b l ∧ tri c d l

/-- Cost conservation for the two actual neighbors of a repaired star.
The two shared endpoint labels need not agree, in either band, and no
restriction is made on the other intermediate slice colors or tags. -/
theorem frontier (p₁ q₁ t₁ p₂ q₂ t₂ u v x y : Int)
    (hU:tri p₁ t₁ u) (hV:tri q₁ t₁ v)
    (hX:four u x p₂ t₂) (hY:four v y q₂ t₂) :
    u-v ≤ p₁+q₁ ∧ v-u ≤ p₁+q₁ ∧
    y-x ≤ u+v+p₂+q₂ ∧ x-y ≤ u+v+p₂+q₂ ∧
    y-x ≤ 2*u+p₁+q₁+p₂+q₂ ∧ y-x ≤ 2*v+p₁+q₁+p₂+q₂ := by
  obtain ⟨l,hl,hm⟩:=hX
  obtain ⟨z,hz,hn⟩:=hY
  unfold tri at hU hV hl hm hz hn
  omega

/-- If both cut data vanish, equality forces a unique intermediate
middle radial on the second actual band and forces both outer recouplings
onto their extremal facets. -/
theorem saturation (w x y t : Int) (hX:tri w (2*x) t)
    (hY:tri w (2*y) t) (hw:w=y-x) :
    t=x+y ∧ t=w+2*x ∧ w+t=2*y := by
  unfold tri at hX hY
  omega

/-- At zero second cut, the surviving four-valent sides couple a leg of
intermediate spin w/2, its new radial w/2+m, and *both* copies of B or C.
The intertwiner is not silently dropped; choose their common root 2*m. -/
theorem double_side (w m z:Int) (hw:0≤w) (hm:0≤m) (hz:0≤z)
    (h:m≤2*z) : four w (w+2*m) (2*z) (2*z) := by
  refine ⟨2*m,?_,?_⟩ <;> unfold tri <;> omega

/-- Exact compact lift of the middle-star intermediary for each allowed
integer final pair X,Y. The intermediate star itself may be half-integral.
All four outer/inner sides of that true middle vertex are covered. -/
theorem lift (x y B C w : Int) (hx:0≤x) (hy:0≤y) (hb:0≤B) (hc:0≤C)
    (hw:width x y B C ≤ w) :
    let m:=base x y B C
    tri w (2*x) (w+2*m) ∧ tri w (2*y) (w+2*m) ∧
      four w (w+2*m) (2*B) (2*B) ∧ four w (w+2*m) (2*C) (2*C) := by
  have w0:=width_nonneg x y B C
  have caps:=base_caps x y B C
  have m0:0≤base x y B C:=by unfold base; omega
  obtain ⟨A,D,_⟩:=suffices_middle x y B C w hx hy hb hc hw
  exact ⟨A,D,double_side _ _ B (by omega) m0 hb caps.2.2.1,
               double_side _ _ C (by omega) m0 hc caps.2.2.2⟩

/-- This bound is sharp on the small fixed-height repaired metric cap
where X<Y and X is safely below both old 2B,2C ceilings. -/
theorem geometric_width (x y B C:Int) (h:x≤y) (hb:x≤2*B) (hc:x≤2*C) :
    width x y B C = y-x := by
  unfold width base
  omega

#print axioms frontier
#print axioms saturation
#print axioms lift
end LQG.SpinFoam.RepairedCapTwoBandFrontier
