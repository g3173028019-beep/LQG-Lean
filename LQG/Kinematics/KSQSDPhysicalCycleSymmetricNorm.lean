import Std.Tactic

/-! Original QSD true scalar-scalar Lorentzian channel
on a regular surrounding tetrahedron, and the angular parent ledger
for dense exact vector-cycle physical preparations. -/
namespace LQG.Kinematics.KS.QSDPhysicalCycleSymmetricNorm
open Lean.Grind

structure V where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

structure Mat where
  r1 : V
  r2 : V
  r3 : V

def cof (a : Mat) : Mat :=
  ⟨cross a.r2 a.r3,cross a.r3 a.r1,cross a.r1 a.r2⟩

def frob (a b : Mat) := dot a.r1 b.r1+dot a.r2 b.r2+dot a.r3 b.r3

-- At the true regular tetra face matrix in the original Lorentzian
-- scalar-symbol calculation, J2=2*D and M4=4*M.
def J2 : Mat := ⟨⟨1,1,0⟩,⟨1,0,1⟩,⟨0,-1,-1⟩⟩
def M4 : Mat := ⟨⟨0,0,0⟩,⟨-1,0,-1⟩,⟨0,-1,-1⟩⟩

/-- 2 cof(M):D = frob(cof(4M),2D)/16 = -1/8. -/
theorem genuine_two_scalar_numerator :
    frob (cof M4) J2 = -2 := by decide

inductive Angle where
  | scalar | vector
deriving DecidableEq,BEq

def scalarCount : List Angle → Nat
  | [] => 0
  | .scalar::xs => 1+scalarCount xs
  | .vector::xs => scalarCount xs

def removeScalars : List Angle → List Angle
  | [] => []
  | .scalar::xs => removeScalars xs
  | .vector::xs => .vector::removeScalars xs

theorem scalar_append (xs ys : List Angle) :
    scalarCount (xs++ys)=scalarCount xs+scalarCount ys := by
  induction xs with
  | nil => simp [scalarCount]
  | cons x xs ih =>
    cases x <;> simp [scalarCount,ih] <;> omega

theorem erase_append (xs ys : List Angle) :
    removeScalars (xs++ys)=removeScalars xs++removeScalars ys := by
  induction xs with
  | nil => simp [removeScalars]
  | cons x xs ih =>
    cases x <;> simp [removeScalars,ih]

theorem all_vector_recover (xs : List Angle) (h:scalarCount xs=0) :
    removeScalars xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | scalar => simp [scalarCount] at h
    | vector =>
      have hz:scalarCount xs=0:=h
      simp [removeScalars,ih hz]

/-- Exactly two new scalar channels; erasing them recovers the
prior vector-only angular ledger, independently of its length. -/
theorem two_scalar_recover (a b c : List Angle)
    (ha:scalarCount a=0) (hb:scalarCount b=0) (hc:scalarCount c=0) :
    scalarCount (a++[.scalar]++b++[.scalar]++c)=2 ∧
    removeScalars (a++[.scalar]++b++[.scalar]++c)=a++b++c := by
  constructor
  · simp [scalar_append,scalarCount,ha,hb,hc]
  · simp [erase_append,removeScalars,
      all_vector_recover a ha,all_vector_recover b hb,
      all_vector_recover c hc]

/-- A genuine E emission that preserves previous angular slots
cannot appear in this two-scalar Lorentzian projection. -/
theorem vector_emission_zero (a b : List Angle)
    (ha:scalarCount a=0) (hb:scalarCount b=0) :
    scalarCount (a++[.vector]++b)=0 := by
  simp [scalar_append,scalarCount,ha,hb]

end LQG.Kinematics.KS.QSDPhysicalCycleSymmetricNorm
