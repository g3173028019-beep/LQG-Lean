import LQG.Kinematics.KSTetrahedralDipoleRigging

/-! Extended non-C¹ spatial graph automorphisms change the true
oriented AL germ data; even unsigned volume need not descend. -/
namespace LQG.Kinematics.KS.ExtendedDiffeoVolume
open Lean.Grind
open LQG.Kinematics.KS.TetrahedralDipole

variable {R : Type} [CommRing R]
/-- The independent odd arm permutation imposes one extra condition
on the actual two-dimensional magnetic invariant found previously. -/
theorem independent_odd_fixed (a b : R) :
    matched a b=(a,b) ↔ a+2*b=0 := by
  unfold matched
  simp only [Prod.mk.injEq]
  constructor
  · intro h; grind only
  · intro h; grind only

abbrev V := Int × Int × Int
def det (a b c : V) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-
  a.2.1*(b.1*c.2.2-b.2.2*c.1)+
  a.2.2*(b.1*c.2.1-b.2.1*c.1)
def sign (n : Int) : Int := if n>0 then 1 else if n<0 then -1 else 0
def gsign (a b c d : V) :=
  sign (det a b c)-sign (det a b d)+sign (det a c d)-sign (det b c d)

theorem true_germ_change :
    gsign (1,1,1) (1,-1,-1) (-1,1,-1) (-1,-1,1)=4 ∧
    gsign (1,0,0) (0,1,0) (-1,0,0) (0,-1,0)=0 := by
  decide +kernel

/-- Twice the symmetric-square character sum numerator for
S3 (identity, three transpositions and two cycles). -/
theorem extended_dimension_numerator (r u t : R) :
    (r^2+r)+3*(u^2+r)+2*(t^2+t)=r^2+4*r+3*u^2+2*t^2+2*t := by
  grind only

end LQG.Kinematics.KS.ExtendedDiffeoVolume
