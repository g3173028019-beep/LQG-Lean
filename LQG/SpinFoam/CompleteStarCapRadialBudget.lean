import LQG.SpinFoam.OneRingSeamRadialThreshold
/-! True all-nonzero exterior-spin support with one old matched bivalent
input. Everything here uses doubled labels except existing `quadEqual`
which denotes two copies of an undoubled integer matching colour. -/
namespace LQG.SpinFoam.CompleteStarCapRadialBudget
open LQG.SpinFoam.OneRingSeamRadialThreshold

def dist (x y:Int):Int:=max (x-y) (y-x)

/-- Distinct edges in the real 6-cycle fall into two alternating covers.
Each of the two effective chords uses the actual interior rank-two
triangle constraints, not a fictitious seam-only admissibility. -/
theorem one_band_lower (x7 x11 y4 y8 r3 r7 r4 r12 r8 r11 t5 t9:Int)
    (a:tri r3 r7 x7) (b:tri r3 r11 x11) (c:tri r12 r4 y4) (d:tri r12 r8 y8)
    (e:tri r7 t5 x7) (f:tri r4 t5 y4) (g:tri r11 t9 x11) (h:tri r8 t9 y8) :
    y4+y8+dist x7 x11 ≤ r3+r7+r4+r12+r8+r11 := by
  unfold tri at a b c d e f g h
  unfold dist
  omega

theorem uniform_lift (x t :Int) (hx:0≤x) (ht:0≤t) : tri t (dist x t) x := by
  unfold dist tri
  omega

/-- No missing matched-side intertwiner: all eight peripheral spins
are integers here, and the radial difference is bounded by the original
colour difference, independently of the common rank-two radial t. -/
theorem matched_lift (a x y t:Int) (ha:0≤a) (hw:dist x y≤2*a) :
    quadEqual a (2*dist x t) (2*dist y t) := by
  apply matched <;> unfold dist at * <;> omega

theorem attain (x7 x11 y4 y8:Int) (h1:x7≤y4) (h2:x7≤y8)
    (h3:x11≤y4) (h4:x11≤y8) :
    let t:=min x7 x11
    2*t+dist x7 t+dist x11 t+dist y4 t+dist y8 t=y4+y8+dist x7 x11 := by
  unfold dist
  omega

/-- In arbitrary depth the physical cut face itself changes colour.
Its intermediate labels are genuine seam blocks in the Kraus map. -/
inductive SideWalk : Int → Int → Int → Prop where
  | start (a:Int) : SideWalk a a 0
  | step {start old cost new p q l:Int} : SideWalk start old cost →
      tri old new l → tri p q l → SideWalk start new (cost+p+q)

theorem all_depth_face {a b R:Int} (h:SideWalk a b R) : dist a b≤R := by
  induction h with
  | start => unfold dist; omega
  | step old cap side ih =>
    unfold tri at cap side; unfold dist at *; omega

/-- Disjoint cut-edge pair lower bound at every physical depth, with
U_v the sum of the shared radial labels at vertex v over the bands. -/
theorem all_depth_cut (x7 x11 y4 y8 u3 u7 u4 u12 u8 u11:Int)
    (n7:0≤u7) (n11:0≤u11) (n4:0≤u4) (n8:0≤u8)
    (a:SideWalk 0 x7 (u3+u7)) (b:SideWalk 0 x11 (u3+u11))
    (c:SideWalk 0 y4 (u12+u4)) (d:SideWalk 0 y8 (u12+u8)) :
    max x7 x11+max y4 y8≤u3+u7+u4+u12+u8+u11 := by
  have h1:=all_depth_face a; have h2:=all_depth_face b
  have h3:=all_depth_face c; have h4:=all_depth_face d
  unfold dist at *; omega

#print axioms one_band_lower
#print axioms matched_lift
#print axioms attain
#print axioms all_depth_cut
end LQG.SpinFoam.CompleteStarCapRadialBudget
