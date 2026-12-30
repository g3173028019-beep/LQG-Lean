import LQG.Kinematics.KSDipoleWilsonContrast

/-! Exact fixed-Planck cylindrical-compression obstruction:
a fine rectangle below coarse scale contains a genuinely absent link
and its single SU(2) matrix occurrence is odd under center inversion. -/
namespace LQG.Kinematics.KS.FixedEtaCylindricalConstraint
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

def negV (a : Vec R) : Vec R := ⟨-a.x,-a.y,-a.z⟩
def negQ (a : Quat R) : Quat R := ⟨-a.s,negV a.v⟩
def invQ (a : Quat R) : Quat R := ⟨a.s,negV a.v⟩

theorem center_right (a b : Quat R) :
    prod a (negQ b)=negQ (prod a b) := by
  cases a with
  | mk as av =>
    cases av
    cases b with
    | mk bs bv =>
      cases bv
      simp only [prod,negQ,negV,dot,cross]
      congr 1 <;> first | grind only | congr 1 <;> grind only

theorem center_left (a b : Quat R) :
    prod (negQ a) b=negQ (prod a b) := by
  cases a with
  | mk as av =>
    cases av
    cases b with
    | mk bs bv =>
      cases bv
      simp only [prod,negQ,negV,dot,cross]
      congr 1 <;> first | grind only | congr 1 <;> grind only

theorem center_inverse (a : Quat R) :
    invQ (negQ a)=negQ (invQ a) := by
  cases a with
  | mk s v =>
    cases v
    simp only [invQ,negQ,negV]
    
/-- Two parallel sides separated by a positive number of fine cells
strictly below the refinement factor cannot both be coarse lines. -/
theorem absent_parallel (x m r : Nat) (hm:0<m) (hr:m<r)
    (h₀:x%r=0) : (x+m)%r≠0 := by
  rw [Nat.add_mod,h₀,Nat.mod_eq_of_lt hr,Nat.zero_add,Nat.mod_eq_of_lt hr]
  omega

/-- Center-invariant averaging of an odd matrix coefficient gives
zero (division by 2 cleared). -/
theorem odd_average_cleared (a : R) (h:a= -a) : 2*a=0 := by grind only

end LQG.Kinematics.KS.FixedEtaCylindricalConstraint
