import Std

/-! # Original mLQC-I sandwiched density on the 4n lattice
For H=Θ/(12πG), N|n⟩=n|n⟩, the dimensionless operator D=N⁻¹HN⁻¹
is four times the matter density in standard ρc units (ℏ=1). This
leaf proves an exact finite-tape sum-of-squares factorization from its
actual five-term couplings, including BOTH boundaries. Hence the mode
bound is a bound on *all* geometric packets, not just a Fourier-symbol
estimate. It then verifies the rigorous three-row negative certificate
on the true vertical positive-sector projection of |4⟩ at γ=1.
The calibrated projector generating function/preparation and infinite
Hilbert closure are analytic; the short projector jet is solved here.
See tr-actual-sandwiched-density.md for the two orderings distinguished. -/
namespace LQG.Phenomenology.TRActualDensity
open Std Lean.Grind

section FiniteTape
variable {R : Type} [Field R]

def h0 (xs : List R) : R := xs.headD 0
def h1 (xs : List R) : R := xs.tail.headD 0

/-- The local contribution to 4 times the physical density form, in
h_n=f_n/√n, at volume |ν|=4n. d and u denote h_(n+1),h_(n+2).
The first and second neighbor terms count both symmetric matrix entries. -/
def wire (g n b d u : R) : R :=
    2*(1-3*g)*n*b*b + 4*g*(2*n+1)*b*d - 2*(1+g)*(n+1)*b*u

def localSq (g cap z n a b d : R) : R :=
    4*cap*n*b*b - (1+g)*n*(a+d-2*z*b)*(a+d-2*z*b)

/-- Boundary flux for the change from centered square to forward edge sum. -/
def flux (g n a b d : R) : R :=
    -(1+g)*n*a*a+(1+g)*(n-1)*b*b+4*g*n*a*b-2*(1+g)*n*a*d

theorem oneCell (g cap z n a b d u : R)
    (zChoice : (1+g)*z=g) (capChoice : cap+z=1) :
    localSq g cap z n a b d - wire g n b d u =
      flux g n a b d - flux g (n+1) b d u := by
  unfold localSq wire flux
  grind

def wires (g n : R) : List R → R
  | [] => 0
  | b::xs => wire g n b (h0 xs) (h1 xs) + wires g (n+1) xs

/-- The last centered square is nonzero at the first empty label (unless
the tape endpoint itself vanishes).  Ignoring it yields a wrong edge test. -/
def squares (g cap z n a : R) : List R → R
  | [] => -(1+g)*n*a*a
  | b::xs => localSq g cap z n a b (h0 xs) + squares g cap z (n+1) b xs

theorem finiteFlux (g cap z : R) (hz : (1+g)*z=g) (hc : cap+z=1)
    (xs : List R) (n a : R) :
    squares g cap z n a xs - wires g n xs = flux g n a (h0 xs) (h1 xs) := by
  induction xs generalizing n a with
  | nil => unfold squares wires flux h0 h1; simp; grind
  | cons b xs ih =>
    have X:=oneCell g cap z n a b (h0 xs) (h1 xs) hz hc
    have Y:=ih (n+1) b
    change localSq g cap z n a b (h0 xs) + squares g cap z (n+1) b xs -
       (wire g n b (h0 xs) (h1 xs) + wires g (n+1) xs) = flux g n a b (h0 xs)
    grind

/-- Exact original row assembly. No restriction on finite support
length, on the signs of the original tape values, or on γ-dependent
endpoint values beyond the stated physical parameter identities. -/
theorem actual_finite_factorization (g cap z : R) (hz : (1+g)*z=g)
    (hc : cap+z=1) (xs : List R) :
    wires g 1 xs=squares g cap z 1 0 xs := by
  have h:=finiteFlux g cap z hz hc xs 1 0
  unfold flux at h
  grind

/-- Bulk symbol in the oscillatory phase c=cos θ.  The upper edge is
the same cap as the exact finite-tape inequality, not a larger one. -/
theorem bulk_square (g cap z c : R) (hz : (1+g)*z=g) (hc : cap+z=1) :
    (1-c*c)-g*(1-c)*(1-c)=cap-(1+g)*(c-z)*(c-z) := by grind

end FiniteTape

/-- The calibrated negative first-column generator is
(1-z)/(sqrt(1+z²)(1+z+sqrt(1+z²))²).  At powers 0...3 its denominator
is 4+4z+5z²+3z³.  This checks the true *positive* projected column,
not a truncation of the gravitational spectrum. -/
theorem vertical_column (b0 b1 b2 b3 : Rat)
    (e0:4*b0=1) (e1:4*b1+4*b0= -1)
    (e2:4*b2+4*b1+5*b0=0) (e3:4*b3+4*b2+5*b1+3*b0=0) :
    (1-b0=3/4) ∧ (-b1=1/2) ∧ (-b2= -3/16) ∧ (-b3= -1/4) := by grind

def threeLoss (h1 h2 h3 h4 : Rat) : Rat :=
  let l1 := (h2-h1)/2
  let l2 := (h1+h3-h2)/2
  let l3 := (h2+h4-h3)/2
  l1*l1+2*l2*l2+3*l3*l3

/-- h_n = [sqrt(n) f_n]/n.  The positive projected e₁ has norm²=3/4.
Throwing away all further *nonnegative* square losses gives a strictly
negative rigorous upper bound on its full density, despite h∈ran Π⁺. -/
theorem negative_density_certificate :
    let p : Rat := 3/4
    let loss := threeLoss (3/4) ((1/2)/2) ((-3/16)/3) ((-1/4)/4)
    loss=105/512 ∧ (p/2-2*loss)/p = -3/64 ∧
      (p/2-2*loss)/(4*p) = -3/256 ∧ (p/2-2*loss)<0 := by dsimp [threeLoss]; grind

end LQG.Phenomenology.TRActualDensity
#print axioms LQG.Phenomenology.TRActualDensity.actual_finite_factorization
#print axioms LQG.Phenomenology.TRActualDensity.bulk_square
#print axioms LQG.Phenomenology.TRActualDensity.vertical_column
#print axioms LQG.Phenomenology.TRActualDensity.negative_density_certificate
