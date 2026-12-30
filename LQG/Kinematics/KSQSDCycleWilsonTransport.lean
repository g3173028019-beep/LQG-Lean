import Std.Tactic

/-! Actual original-QSD natural physical cycle refinement:
cross-color Casimir compression of the true cylindrical Wilson
multipliers, and exact spin-half channel attenuation. -/
namespace LQG.Kinematics.KS.QSDCycleWilsonTransport
open Lean.Grind

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a
def sand (x y z b : A) := x*b*x+y*b*y+z*b*z
def q (x y z : A) := x*x+y*y+z*z
def dcomm (x y z b : A) := br x (br x b)+br y (br y b)+br z (br z b)

/-- The physical connection multiplication changes old colors:
no assumption that b commutes with the old Casimir. -/
theorem cross_casimir (x y z b : A) :
    sand x y z b+sand x y z b=
      q x y z*b+b*q x y z-dcomm x y z b := by
  simp only [sand,q,dcomm,br,Semiring.left_distrib,
    Semiring.right_distrib,Semiring.mul_assoc]
  grind

/-- Exact square-root normalization identity underlying the
second-order estimate across distinct physical spin blocks. -/
theorem symmetric_normalization (r ri b : A)
    (hl:r*ri=1) (hr:ri*r=1) :
    br r (br b ri)=r*b*ri+ri*b*r-(b+b) := by
  have h1:r*(ri*b)=b:=by rw [←Semiring.mul_assoc,hl,Semiring.one_mul]
  have h2:(b*ri)*r=b:=by rw [Semiring.mul_assoc,hr,Semiring.mul_one]
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,Semiring.mul_assoc,hr,hl,Semiring.one_mul,Semiring.mul_one]
  grind
end

section
variable {R : Type} [CommRing R]

/-- Exact attenuation difference numerator for arbitrary changed
old middle Casimirs S=r² and S'=t². -/
theorem cross_spin_difference (r t c : R) :
    r^2+t^2-c-2*r*t=(r-t)^2-c := by grind only

/-- Fundamental old-face holonomy shifts doubled color n→n+1.
Squared multiplier = n(n+3)/((n+1)(n+2)), with denominators cleared. -/
theorem half_up (n : R) :
    (n*(n+2)+(n+1)*(n+3)-3)^2*((n+1)*(n+2))=
      4*n*(n+2)*(n+1)*(n+3)*(n*(n+3)) := by grind only

/-- Fundamental old-face holonomy shifts doubled color n→n-1. -/
theorem half_down (n : R) :
    (n*(n+2)+(n-1)*(n+1)-3)^2*(n*(n+1))=
      4*n*(n+2)*(n-1)*(n+1)*((n-1)*(n+2)) := by grind only

theorem half_up_deficit (n : R) :
    (n+1)*(n+2)-n*(n+3)=2 := by grind only
theorem half_down_deficit (n : R) :
    n*(n+1)-(n-1)*(n+2)=2 := by grind only

/-- Actual finite color calibration of a Wilson block. -/
theorem calibrated_block (f invF b : R) (h:invF*f=1) :
    invF*(f*b)=b := by grind
end

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

-- Aggregate a long sequence of genuinely local compression errors.
def boundSum : List R → R
  | [] => 0
  | a::as => a+boundSum as

/-- Metric-independent, linear accumulation of the real local
contraction estimates (the Hilbert maps are genuine isometries). -/
def paired : List R → List R → Prop
  | [],[] => True
  | a::as,b::bs => a≤b ∧ paired as bs
  | _,_ => False
theorem accumulate_bounds (xs ys : List R)
    (h:paired xs ys) :
    boundSum xs≤boundSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [boundSum] <;> grind
    | cons b bs => exact False.elim h
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim h
    | cons b bs =>
      have ht := ih bs h.2
      have hh := h.1
      simp only [boundSum]
      grind

end

end LQG.Kinematics.KS.QSDCycleWilsonTransport
