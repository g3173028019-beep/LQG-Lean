import LQG.SpinFoam.OneRingSeamRadialThreshold
/-! Doubled labels. One genuine shared cut fixes *all* four interior
radials of the full-colour half without discarding independent histories. -/
namespace LQG.SpinFoam.CompleteCapForcedKrausRadials
open LQG.SpinFoam.OneRingSeamRadialThreshold

theorem unique_interior (b c r f t u:Int) (h0:tri 0 r b)
    (hc:tri (2*b+2*c) f c)
    (h5:tri t r b) (k5:tri t f c) (h9:tri u r b) (k9:tri u f c) :
    r=b ∧ f=2*b+c ∧ t=2*b ∧ u=2*b := by
  unfold tri at *; omega

/-- The actual two types of seam-periphery endpoints occur on the
other two sides in the centre and on their seam-to-middle neighbors. -/
theorem peripheral_lift (b c x y:Int) (hb:0≤b) (hc:0≤c)
    (hx:b≤x) (hy:c≤y) (hy':y≤2*b+c) :
    tri 0 x x ∧ tri (2*b) x x ∧
    tri (2*b+2*c) (2*b+2*c-y) y ∧ tri (2*b) (2*b+2*c-y) y := by
  unfold tri; omega

theorem interior_lift (b c:Int) (hb:0≤b) (hc:0≤c) :
    tri 0 b b ∧ tri (2*b) b b ∧
    tri (2*b+2*c) (2*b+c) c ∧ tri (2*b) (2*b+c) c := by
  unfold tri; omega

#print axioms unique_interior
#print axioms peripheral_lift
end LQG.SpinFoam.CompleteCapForcedKrausRadials
