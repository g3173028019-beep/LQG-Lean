import Std.Tactic

/-! Original graph-changing QSD: exact all-site commutator ledger and
squared-norm lower bound for sparse local graph dressing. -/
namespace LQG.Kinematics.KS.QSDSparseDressing
open Lean.Grind

section
variable {A : Type} [Ring A]

-- Each pair is the actual local forward map and its adjoint.
def fsum : List (A×A) → A
  | [] => 0
  | p::ps => p.1+fsum ps

def asum : List (A×A) → A
  | [] => 0
  | p::ps => p.2+asum ps

def br (a b : A) := a*b-b*a

def bsum : List (A×A) → A
  | [] => 0
  | p::ps => br p.2 p.1+bsum ps

def separate : List (A×A) → Prop
  | [] => True
  | p::ps =>
    (∀ q ∈ ps, p.2*q.1=q.1*p.2 ∧ q.2*p.1=p.1*q.2) ∧ separate ps

theorem cross_forward (a : A) (xs : List (A×A))
    (hc : ∀ q ∈ xs, a*q.1=q.1*a) :
    a*fsum xs=fsum xs*a := by
  induction xs with
  | nil => simp [fsum,Semiring.mul_zero,Semiring.zero_mul]
  | cons p ps ih =>
    have h1 := hc p (by simp)
    have ht : ∀ q ∈ ps, a*q.1=q.1*a := by
      intro q h
      exact hc q (by simp [h])
    have hh := ih ht
    simp only [fsum,Semiring.left_distrib,Semiring.right_distrib,h1,hh]

theorem cross_adjoint (a : A) (xs : List (A×A))
    (hc : ∀ q ∈ xs, q.2*a=a*q.2) :
    asum xs*a=a*asum xs := by
  induction xs with
  | nil => simp [asum,Semiring.mul_zero,Semiring.zero_mul]
  | cons p ps ih =>
    have h1 := hc p (by simp)
    have ht : ∀ q ∈ ps, q.2*a=a*q.2 := by
      intro q h
      exact hc q (by simp [h])
    have hh := ih ht
    simp only [asum,Semiring.left_distrib,Semiring.right_distrib,h1,hh]

theorem bracket_pair (a b c d : A)
    (h1:b*c=c*b) (h2:d*a=a*d) :
    br (b+d) (a+c)=br b a+br d c := by
  simp only [br,Semiring.left_distrib,Semiring.right_distrib,h1,h2]
  grind

/-- Genuine all-star forward/adjoint commutator identity for
arbitrary finite connected old graph sector: only disjoint local
magnetic slots need commute; no factorized initial state. -/
theorem commutator_sum (xs : List (A×A)) (h : separate xs) :
    br (asum xs) (fsum xs)=bsum xs := by
  induction xs with
  | nil => simp [asum,fsum,bsum,br,Semiring.zero_mul] <;> grind
  | cons p ps ih =>
    have ht := h
    simp only [separate] at ht
    have h1:=cross_forward p.2 ps (fun q hq => (ht.1 q hq).1)
    have h2:=cross_adjoint p.1 ps (fun q hq => (ht.1 q hq).2)
    simp only [asum,fsum,bsum,bracket_pair _ _ _ _ h1 h2, ih ht.2]
end

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- x,y are squared norms of the two forward images, z the real
part of their cross inner product. Completion of the square uses
0≤||a+2b||², no assumed orthogonality of those images.
The adjoint annihilates the local empty sector. -/
theorem local_lower (x y z total adj c C p0 p1 : R)
    (ht:total=x+y+2*z) (hs:0≤x+4*y+4*z)
    (hx:c*p0≤x) (hy:y≤C*p1) (ha:adj≤C*p1) :
    c*p0-4*C*p1≤2*(total-adj) := by grind

structure Site (R : Type) where
  occupied : R
  bracketEnergy : R

def countR : List (Site R) → R
  | [] => 0
  | _::xs => 1+countR xs

def occupation : List (Site R) → R
  | [] => 0
  | s::xs => s.occupied+occupation xs

def totalBracket : List (Site R) → R
  | [] => 0
  | s::xs => s.bracketEnergy+totalBracket xs

/-- Actual total expected number of marked vertices, not total
wavefunction support cardinality. Works for arbitrary entanglement. -/
theorem accumulate (xs : List (Site R)) (c C : R)
    (hloc : ∀ s ∈ xs, c-(c+4*C)*s.occupied≤2*s.bracketEnergy) :
    c*countR xs-(c+4*C)*occupation xs≤2*totalBracket xs := by
  induction xs with
  | nil => simp [countR,occupation,totalBracket] <;> grind
  | cons s ss ih =>
    have h1:=hloc s (by simp)
    have ht:∀ y ∈ ss, c-(c+4*C)*y.occupied≤2*y.bracketEnergy := by
      intro y hy
      exact hloc y (by simp [hy])
    have h2:=ih ht
    simp only [countR,occupation,totalBracket]
    grind

/-- Nonnegative global adjoint norm leaves an actual necessary
occupation budget whenever the forward norm must be small. -/
theorem forward_budget (V occ c C forward backward : R)
    (hb:0≤backward)
    (h:c*V-(c+4*C)*occ≤2*(forward-backward)) :
    c*V≤2*forward+(c+4*C)*occ := by grind

end
end LQG.Kinematics.KS.QSDSparseDressing
