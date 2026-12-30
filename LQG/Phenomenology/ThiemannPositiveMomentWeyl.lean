import Std

/-! # The original *positive* volume moment-form Weyl law
The exterior compact test tape is projected by removing the actual
negative-gravity tower.  At its de Sitter wall each mode is a cosine
on the inner sheet and a decaying real exponential on the outer sheet.
Finite linear moment conditions kill arbitrarily many jets of *both*
sheets before a weighted Sobolev limit. The reverse eigenvalue bound
uses a true diagonal variational square, not equality of two inverses.
Full operator argument: tr-positive-moment-weyl.md. -/
namespace LQG.Phenomenology.TRPositiveMomentWeyl
open Lean.Grind Std
variable {R : Type} [Field R]
structure Row (R : Type) where
  amp : R
  nu : R
  co : R
  si : R

def lin {T : Type} (f : T → R) : List T → R
  | [] => 0
  | x::xs => f x+lin f xs

/-- Angular inner cos(ν(π/2−v)) and its conjugate sine, parametrized
by positive defect v, have derivative matrix ν times this quarter-turn. -/
def turn : Nat → R → R → R × R
  | 0, c, s => (c,s)
  | n+1,c,s => let u:=turn n c s; (u.2,-u.1)

def inner (d c s:R) : Nat → R × R
  | 0 => (c,s)
  | n+1 => let u:=inner d c s n; (d*u.2,-d*u.1)

def outer (d c:R) : Nat → R
  | 0 => c
  | n+1 => -d*(outer d c n)

private theorem inner_scale (d c s:R) (n:Nat) :
    (inner d c s n).1=d^n*(turn n c s).1 ∧
    (inner d c s n).2=d^n*(turn n c s).2 := by
  induction n with
  | zero => simp [inner,turn] <;> grind
  | succ n h => simp [inner,turn,Semiring.pow_succ,h.1,h.2]; grind

private theorem outer_scale (d c:R) (n:Nat) :
    outer d c n=(-1:R)^n*(d^n*c) := by
  induction n with
  | zero => simp [outer] <;> grind
  | succ n h => simp [outer,Semiring.pow_succ,h]; grind

private theorem turn_lin (n:Nat) (a c s x y:R) :
    (turn n (a*c+x) (a*s+y)).1=a*(turn n c s).1+(turn n x y).1 ∧
    (turn n (a*c+x) (a*s+y)).2=a*(turn n c s).2+(turn n x y).2 := by
  induction n with
  | zero => simp [turn]
  | succ n h => simp [turn,h.1,h.2]; grind

private theorem cycle_zero (n:Nat) : turn (R:=R) n 0 0=(0,0) := by
  induction n with
  | zero => rfl
  | succ n h => simp [turn,h] <;> grind

def cosine (n:Nat) (r:Row R) := r.amp*r.nu^n*r.co
def sine (n:Nat) (r:Row R) := r.amp*r.nu^n*r.si
def innerJet (n:Nat) (r:Row R) := r.amp*(inner r.nu r.co r.si n).1
def outerJet (n:Nat) (r:Row R) := r.amp*outer r.nu r.co n

private theorem contracted (n:Nat) (xs:List (Row R)) :
    lin (innerJet n) xs = (turn n (lin (cosine n) xs) (lin (sine n) xs)).1 ∧
    lin (outerJet n) xs = (-1:R)^n*lin (cosine n) xs := by
  induction xs with
  | nil => simp [lin,cycle_zero] <;> grind
  | cons u xs ih =>
    simp only [lin,cosine,sine,innerJet,outerJet]
    have k:=turn_lin n (u.amp*u.nu^n) u.co u.si (lin (cosine n) xs) (lin (sine n) xs)
    have a:=inner_scale u.nu u.co u.si n
    have b:=outer_scale u.nu u.co n
    grind

/-- Independent of tower length and order: annihilating the two actual
frequency moments annihilates the wall jets on both physical sheets.
It is not sufficient to truncate the signed series before imposing
these two constraints. -/
theorem two_wall_jets (n:Nat) (xs:List (Row R))
    (hc:lin (cosine n) xs=0) (hs:lin (sine n) xs=0) :
    lin (innerJet n) xs=0 ∧ lin (outerJet n) xs=0 := by
  have h:=contracted n xs
  rw [hc,hs,cycle_zero] at h
  simp at h; grind

section Variational
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Mode (R:Type) where
  f:R
  g:R
  w:R
  inv:R

/-- Comparing the variational inverse computed on the physical
subspace with the genuine inverse-volume effect. Here w>0 is the
square-root volume weight and inv=1/w; within this algebraic square
only their reciprocal identity is required. Apply on both complex
components, then sum over the full original tape. -/
theorem compressed_inverse_upper (xs:List (Mode R))
    (weights:∀ u∈xs, u.w*u.inv=1) :
    lin (fun u=>2*u.f*u.g-(u.w*u.g)^2) xs ≤
      lin (fun u=>(u.inv*u.f)^2) xs := by
  induction xs with
  | nil => simp [lin] <;> grind
  | cons u xs ih =>
    have hu:=weights u (by simp)
    have tail:=ih (by intro v h; exact weights v (by simp [h]))
    have sq:=OrderedRing.sq_nonneg (a:=u.inv*u.f-u.w*u.g)
    have cr : u.inv*u.f*(u.w*u.g)=u.f*u.g := by grind
    simp only [lin]
    grind
end Variational
end LQG.Phenomenology.TRPositiveMomentWeyl
#print axioms LQG.Phenomenology.TRPositiveMomentWeyl.two_wall_jets
#print axioms LQG.Phenomenology.TRPositiveMomentWeyl.compressed_inverse_upper
