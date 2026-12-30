import Std.Tactic

/-! The signed half-spin dipole is the difference of two actual ordered
Wilson loops. On the round S³ meridians of a closed de Sitter slice the
exact matrix contrast can attain its full SU(2) bound. -/
namespace LQG.Kinematics.KS.DipoleWilsonContrast
open Lean.Grind
variable {R : Type} [CommRing R]

structure Vec (R : Type) where
  x : R
  y : R
  z : R
structure Quat (R : Type) where
  s : R
  v : Vec R

def dot (a b : Vec R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Vec R) : Vec R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def det (a b c : Vec R) := dot (cross a b) c
def prod (a b : Quat R) : Quat R :=
  let t:=cross a.v b.v
  ⟨a.s*b.s-dot a.v b.v,⟨a.s*b.v.x+b.s*a.v.x+t.x,
    a.s*b.v.y+b.s*a.v.y+t.y,a.s*b.v.z+b.s*a.v.z+t.z⟩⟩

theorem ordered_character (a b c : Quat R) :
    2*(prod (prod a b) c).s-2*(prod (prod a c) b).s
        = -4*det a.v b.v c.v := by
  unfold prod det dot cross
  dsimp
  grind only

/-- Components of the three closed loops g_i*g₄⁻¹ from the four actual
tetrahedral meridians, with g₄⁻¹=(c,+a,+a,−a). -/
def fourthInv (c a : R) : Quat R := ⟨c,⟨a,a,-a⟩⟩
def one (c a : R) : Quat R := prod ⟨c,⟨a,a,a⟩⟩ (fourthInv c a)
def two (c a : R) : Quat R := prod ⟨c,⟨a,-a,-a⟩⟩ (fourthInv c a)
def three (c a : R) : Quat R := prod ⟨c,⟨-a,a,-a⟩⟩ (fourthInv c a)

theorem meridian_determinant (c a : R) (unit:c^2+3*a^2=1) :
    det (one c a).v (two c a).v (three c a).v=16*a^3*c := by
  let u := 2*a*(c-a)
  let v := 2*a*(c+a)
  have h₁ : (one c a).v=⟨u,v,0⟩ := by
    dsimp [one,fourthInv,prod,cross,u,v]
    congr 1 <;> grind only
  have h₂ : (two c a).v=⟨v,0,-u⟩ := by
    dsimp [two,fourthInv,prod,cross,u,v]
    congr 1 <;> grind only
  have h₃ : (three c a).v=⟨0,u,-v⟩ := by
    dsimp [three,fourthInv,prod,cross,u,v]
    congr 1 <;> grind only
  calc
    _ = u^3+v^3 := by
      rw [h₁,h₂,h₃]
      dsimp [det,dot,cross]
      grind only
    _ = 16*a^3*c*(c^2+3*a^2) := by
      dsimp [u,v]
      grind only
    _ = _ := by rw [unit]; grind only

theorem meridian_pair (c a : R) :
    (one c a).s=c^2-a^2 ∧
    dot (one c a).v (two c a).v=4*a^2*(c^2-a^2) := by
  unfold one two fourthInv prod dot cross
  dsimp
  constructor <;> grind only

/-- Exact extremal contrast requires equal magnitudes |c|=|a|. -/
theorem contrast_gap (x y : R) :
    (x+3*y)^4-256*y^3*x=(x-y)^2*(x^2+14*x*y+81*y^2) := by grind only

end LQG.Kinematics.KS.DipoleWilsonContrast
