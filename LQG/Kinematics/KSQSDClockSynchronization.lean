import Std.Tactic

/-! Original QSD on disjoint old stars, selected massless clock. These
identities distinguish one homogeneous momentum from a sum of independently
chosen cell clock momenta. The rate coordinate is p_i/v_i. -/
namespace LQG.Kinematics.KS.QSDClockSynchronization
open Lean.Grind

structure Cell (R : Type) where
  volume : R
  rate : R

section
variable {R : Type} [CommRing R]

def vol : List (Cell R) → R
  | [] => 0 | c::xs => c.volume+vol xs
def mom : List (Cell R) → R
  | [] => 0 | c::xs => c.volume*c.rate+mom xs
def kin2 : List (Cell R) → R
  | [] => 0 | c::xs => c.volume*c.rate^2+kin2 xs
def row (c : Cell R) : List (Cell R) → R
  | [] => 0 | d::xs => c.volume*d.volume*(c.rate-d.rate)^2+row c xs
def defect : List (Cell R) → R
  | [] => 0 | c::xs => row c xs+defect xs

theorem row_moments (c : Cell R) (xs : List (Cell R)) :
    row c xs = c.volume*(c.rate^2*vol xs-2*c.rate*mom xs+kin2 xs) := by
  induction xs with
  | nil => simp [row,vol,mom,kin2]; grind
  | cons d ds ih =>
    simp only [row,vol,mom,kin2,ih]
    grind

/-- Weighted Gram defect, for arbitrary finite volumes and momenta. -/
theorem clock_square_defect (xs : List (Cell R)) :
    vol xs*kin2 xs-(mom xs)^2 = defect xs := by
  induction xs with
  | nil => simp [defect,vol,mom,kin2]; grind
  | cons c cs ih =>
    simp only [defect,vol,mom,kin2,row_moments]
    grind

theorem rationalized_clock_mismatch (xs : List (Cell R)) (g : R)
    (h : g^2=vol xs*kin2 xs) :
    (g-mom xs)*(g+mom xs)=defect xs := by
  have h2:=clock_square_defect xs
  grind

/-- Equal-volume synchronization: control by the fluctuations relative
to ANY reference clock k, not by matching the one-cell marginal laws. -/
theorem remote_reference_reverse_triangle (n s q k g : R)
    (h : g^2=n*q) :
    n*(q-2*k*s+n*k^2)-(g-n*k)^2=2*n*k*(g-s) := by grind

/-- On a product of identical, independent positive preparations the
expected pair defect is n(n-1) times the one-cell variance. -/
theorem product_clock_pair_variance (n m q : R) :
    n^2*q-(n*q+n*(n-1)*m^2)=n*(n-1)*(q-m^2) := by grind
end

section
variable {A : Type} [Ring A]
def comm (a b : A) := a*b-b*a

/-- A remote clock commutes with the local geometric projector. The
uncertainty bound therefore controls the *local* current by clock mismatch. -/
theorem remote_clock_subtraction (k r x : A) (h : r*x=x*r) :
    comm k x=comm (k-r) x := by
  simp only [comm,Ring.sub_eq_add_neg,Semiring.right_distrib,
    Semiring.left_distrib,Ring.neg_mul,Ring.mul_neg]
  grind

/-- If local and remote clock agree on both preparation wings, even an
unbounded local meter on its common core has zero first-order rate. -/
theorem synchronized_wings (p k r x : A)
    (hleft : p*k=p*r) (hright : k*p=r*p) (h : r*x=x*r) :
    p*(k*x-x*k)*p=0 := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]
  have h1:=congrArg (fun t:A => t*(x*p)) hleft
  have h2:=congrArg (fun t:A => p*(x*t)) hright
  have h3:=congrArg (fun t:A => p*(t*p)) h
  simp only [Semiring.mul_assoc] at h1 h2 h3
  grind
end
end LQG.Kinematics.KS.QSDClockSynchronization
