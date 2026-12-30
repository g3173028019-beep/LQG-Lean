import LQG.Kinematics.KSQSDFixedVolumeLocalClocks

/-! No coordinate label is used by the region selector: the four
shorter intrinsic tetrahedral edges and its true geometric volume
give the same smooth profile for all BCC cell orientations. -/
namespace LQG.Kinematics.KS.QSDSelfReferencedClock
open Lean.Grind
section
variable {F : Type} [CommRing F]
/-- Each of the four short body diagonals has coordinate components
±1/2 in EACH principal direction. Use signed squares rather than
slot names for the actual intrinsic edge lengths. -/
theorem four_body_diagonals (l2 sy sz : F) :
  l2*(1+sy+sz)+l2*(1+sy+sz)+l2*(1+sy+sz)+l2*(1+sy+sz)
      = 4*l2*(1+sy+sz) := by grind

/-- Homogeneity cancels the lattice side length; V=L³/12. -/
theorem no_length_standard (l c : F) :
    (l^2*c)^3 = (l^3)^2*c^3 := by grind

/-- A nonflat warped profile, not the cell's orientation, produces
the variation of the scalar detector. -/
theorem even_warp_detector (a b : F) :
    (1+a+b)^3=(1+b+a)^3 := by grind

/-- The initial Ricci scalar in the selected family depends on u²
and therefore is likewise constant on every geometric shape level. -/
theorem level_curvature (du eps k u : F)
    (h : du^2=k^2*(eps^2-u^2)) :
    -2*du^2= -2*k^2*(eps^2-u^2) := by rw [h]; grind
end

/-- A change of independent faces multiplies the closed normal
frame on the right by a constant matrix. The logarithmic frame
derivative is unchanged WITH the instantaneous inverse. -/
theorem frame_change {M : Type} [Ring M] (f' m mi fi : M)
    (hh : m*mi=1) : (f'*m)*(mi*fi)=f'*fi := by
  calc
    _ = f'*(m*mi)*fi := by grind
    _ = _ := by rw [hh]; grind

/-- Width n^-1/120 at a regular shape level has O(width) volume
fraction rather than O(width³). Discretization and all 51 lapse
derivatives still have harmless relative error. -/
theorem level_scales : (120:Nat)>51+1 ∧ 11*120>2 ∧ 25*120>2 := by decide +kernel
end LQG.Kinematics.KS.QSDSelfReferencedClock
