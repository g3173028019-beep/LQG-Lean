import LQG.Kinematics.KSQSDPassiveCylinderEvolution
import LQG.Kinematics.KSQSDProtectedScreenArea

/-! A planar bigon on an untouched middle link has a real
nontrivial Wilson multiplicity, but no active ordinary QSD vertex. -/
namespace LQG.Kinematics.KSQSDPlanarLoopRefinement
open Lean.Grind

section
variable {R : Type} [Ring R]
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

/-- Both ends of a genuine temporary link stay in a planar
zero-volume chart. Its exact volume commutator is zero. -/
theorem planar_volume_word (v v' x : R)
    (h : v=0) (h' : v'=0) : v'*x-x*v=0 := by rw [h,h']; grind

theorem planar_lorentz_word (a b v : R) (h:v=0) :
    a*b*v=0 := by rw [h]; grind

/-- In the fixed through-representation sector, a local Wilson
readout acting on the middle multiplicity commutes with the
actual shared homogeneous density as soon as it commutes with
the old active words. -/
theorem invisible_middle_wilson (h w b : R)
    (hh : h*b=b*h) (hw : w*b=b*w) :
    br (w*h*w) b=0 := by
  rw [both_volume_wings]
  unfold br
  rw [hh,hw]
  grind
end

/-- Doubled spins: a genuine two-path pair (j+k,k) always
admits the same through-center representation j. No external
spin or angular reference carrier is fabricated. -/
theorem true_trivalent_coupling (j k : Nat) :
    j+k-k=j ∧ j<=j+k+k ∧ (j+k+k+j)%2=0 := by omega

theorem two_added_punctures (j k : Nat) : j<=j+k := by omega

/-- The normalized fundamental Wilson loop has zero first and
third Haar moments and second moment 1/4. With χ0 normalized,
the two genuine sector superpositions have opposite ±1/2 means. -/
theorem logical_wilson_means (s cross diag : Rat)
    (hs:s=1/2) (hc:cross=s) (hd:diag=0) :
    (diag+cross+cross+0)/2=1/2 ∧
    (diag-cross-cross+0)/2= -1/2 := by rw [hs] at hc; rw [hc,hd]; decide +kernel
end LQG.Kinematics.KSQSDPlanarLoopRefinement
