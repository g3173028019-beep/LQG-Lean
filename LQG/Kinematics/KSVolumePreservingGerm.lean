import LQG.Kinematics.KSExtendedDiffeoVolume

/-! Local characterization by the actual four-leg AL orientation
coefficient, not the full ternary orientation datum assumed a priori. -/
namespace LQG.Kinematics.KS.VolumePreservingGerm
open Lean.Grind
open LQG.Kinematics.KS.ExtendedDiffeoVolume

def neg (a : V) : V := (-a.1,-a.2.1,-a.2.2)

theorem sign_neg (x : Int) : sign (-x)= -sign x := by
  unfold sign
  repeat first | split | omega

/-- The antipodal-pair four-ray AL coefficient is exactly twice the
orientation of the remaining actual triple. -/
theorem antipodal_germ (a b c : V) :
    gsign a b c (neg a)= 2 * sign (det a b c) := by
  have h₁ : det a b (neg a)=0 := by
    simp only [det,neg]
    grind only
  have h₂ : det a c (neg a)=0 := by
    simp only [det,neg]
    grind only
  have h₃ : det b c (neg a)= -det a b c := by
    simp only [det,neg]
    grind only
  unfold gsign
  rw [h₁,h₂,h₃,sign_neg]
  have hz : sign 0=0 := by decide
  rw [hz]
  grind only

/-- First coordinate of the actual four-ray cofactor linear
relation; the other coordinate rows have the same alternating
determinants. Together the signs encode enclosing the origin. -/
theorem cofactor_relation (a b c d : V) :
    det a b c*d.1-det a b d*c.1+det a c d*b.1-det b c d*a.1=0 ∧
    det a b c*d.2.1-det a b d*c.2.1+det a c d*b.2.1-
      det b c d*a.2.1=0 ∧
    det a b c*d.2.2-det a b d*c.2.2+det a c d*b.2.2-
      det b c d*a.2.2=0 := by
  simp only [det]
  constructor
  · grind only
  · constructor <;> grind only

end LQG.Kinematics.KS.VolumePreservingGerm
