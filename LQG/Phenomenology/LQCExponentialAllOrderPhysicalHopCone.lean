import Std.Tactic

/-! Formal all-order outward wave-cone proof, not finite testing of
a few modules or volumes. Once the true center expansion is known,
every upper neighboring coefficient of the original three-term
clock equation is uniquely fixed. Center coefficients of higher
orders cannot affect the first arrival. -/
namespace LQG.Phenomenology.ExponentialAllOrderPhysicalHopCone
open Lean.Grind

section WaveCone
variable {R : Type} [CommRing R]

/-- p is formal inverse-clock order, h is upward distance from the
true parent volume j. The four multipliers include the division by
the actual (nonzero) original quadratic frequency detuning. -/
structure Stencil (R : Type) where
  time : Nat → Nat → R
  diag : Nat → Nat → R
  lo   : Nat → R
  hi   : Nat → R

def nextLayer (S : Stencil R) (center : Nat → R) (p : Nat)
    (previous current : Nat → R) : Nat → R
  | 0 => center (p+2)
  | h+1 => S.time p h*current (h+1) + S.diag p h*previous (h+1)
            + S.lo h*previous h + S.hi h*previous (h+2)

def firstLayer (x : R) : Nat → R
  | 0 => x
  | _+1 => 0

def pair (S : Stencil R) (center : Nat → R) : Nat → (Nat→R) × (Nat→R)
  | 0 => (firstLayer (center 0), firstLayer (center 1))
  | p+1 =>
    let z := pair S center p
    (z.2, nextLayer S center p z.1 z.2)

def coeff (S : Stencil R) (center : Nat → R) (p h : Nat) :=
  (pair S center p).1 h

theorem row (S : Stencil R) (c : Nat → R) (p h : Nat) :
    coeff S c (p+2) (h+1) =
    S.time p h*coeff S c (p+1) (h+1) + S.diag p h*coeff S c p (h+1)
      + S.lo h*coeff S c p h + S.hi h*coeff S c p (h+2) := by rfl

/-- Two reciprocal-clock orders are necessary per authentic
geometric link, to *all* p and h and arbitrary center corrections. -/
theorem zero_before (S : Stencil R) (c : Nat → R) (p h : Nat)
    (early : p<2*h) : coeff S c p h=0 := by
  induction p using Nat.strongRecOn generalizing h with
  | ind p ih =>
    cases p with
    | zero =>
      cases h with
      | zero => omega
      | succ n => rfl
    | succ q =>
      cases q with
      | zero =>
        cases h with
        | zero => omega
        | succ n => rfl
      | succ q =>
        cases h with
        | zero => omega
        | succ h =>
          rw [row]
          rw [ih (q+1) (by omega) (h+1) (by omega),
              ih q (by omega) (h+1) (by omega),
              ih q (by omega) h (by omega),
              ih q (by omega) (h+2) (by omega)]
          grind

def product (lo : Nat→R) : Nat→R
  | 0 => 1
  | h+1 => lo h * product lo h

/-- At first contact the transfer is exactly the product of the
physical outward links. Neither repeated diagonal time terms, a
downward detour, nor a change in higher center coefficients enters. -/
theorem first_contact (S : Stencil R) (c : Nat→R) (h : Nat) :
    coeff S c (2*h) h = product S.lo h * c 0 := by
  induction h with
  | zero => change c 0=1*c 0; grind
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega, row]
    rw [zero_before S c (2*h+1) (h+1) (by omega),
        zero_before S c (2*h) (h+1) (by omega),
        zero_before S c (2*h) (h+2) (by omega), ih]
    change _= (S.lo h * product S.lo h)*c 0
    grind

/-- The i^p quadrature contributes (−1)^h, canceling the signed
link product and giving the positive true outward amplitudes. -/
theorem remove_sign (f : Nat→R) (n : Nat) :
    (-1:R)^n * product (fun k => -(f k)) n = product f n := by
  induction n with
  | zero => change (-1:R)^0*1=1; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    change _ = f n*product f n
    calc
      _=f n*((-1:R)^n * product (fun k => -(f k)) n) := by
        change ((-1:R)^n * (-1)) * (-(f n)*_) = _
        grind
      _=_ := by rw [ih]
end WaveCone

/-- Physical row for the **raw** (1/n count-weighted) volume
coordinate rather than a guessed linear hopping model. h is the
number of already traversed links, so k=j+h+1. w_p=i^(−p)v_p. -/
def rawOriginal (j : Nat) (omega d2 κ m : Rat) : Stencil Rat where
  time p h :=
    let n : Rat := (h:Rat)+1
    2*omega*((p:Rat)+1)/(d2*n*(2*(j:Rat)+n))
  diag p h :=
    let n : Rat := (h:Rat)+1
    ((p:Rat)*((p:Rat)+1)+2*κ*((j:Rat)+n)^2+m)/(d2*n*(2*(j:Rat)+n))
  lo h :=
    let n : Rat := (h:Rat)+1
    let k : Rat := (j:Rat)+n
    Neg.neg (κ*k*(k-1/2)/(d2*n*(2*(j:Rat)+n)))
  hi h :=
    let n : Rat := (h:Rat)+1
    let k : Rat := (j:Rat)+n
    Neg.neg (κ*k*(k+1/2)/(d2*n*(2*(j:Rat)+n)))

def rawUp (j : Nat) (d2 κ : Rat) (h : Nat) : Rat :=
  let n : Rat := (h:Rat)+1
  let k : Rat := (j:Rat)+n
  κ*k*(k-1/2)/(d2*n*(2*(j:Rat)+n))

theorem original_first_contact (j h : Nat) (omega d2 κ m : Rat)
    (center : Nat→Rat) (unit : center 0=1) :
    (-1:Rat)^h * coeff (rawOriginal j omega d2 κ m) center (2*h) h =
    product (rawUp j d2 κ) h := by
  rw [first_contact,unit]
  change (-1:Rat)^h*(product (fun k => -(rawUp j d2 κ k)) h*1)=_
  rw [Lean.Grind.Semiring.mul_one]
  exact remove_sign _ _

/-- Nonzero physical denominators in the actual parameter range. -/
theorem detuning_positive (j h : Nat) (d2 : Rat) (pos : 0<d2) :
    0<d2*((h:Rat)+1)*(2*(j:Rat)+((h:Rat)+1)) := by
  have j0 := Rat.natCast_nonneg (a:=j)
  have h0 := Rat.natCast_nonneg (a:=h)
  exact Rat.mul_pos (Rat.mul_pos pos (by grind)) (by grind)

end LQG.Phenomenology.ExponentialAllOrderPhysicalHopCone
