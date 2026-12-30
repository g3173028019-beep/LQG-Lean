import Lean

/-! On the actual rotation slice of the two-vertex Lorentz integral,
each ray mass is Fubini–Study and the relative boost phase is one.
The two projective integrations reduce (unnormalized) to
π² χ_n(H)/(n+1)², H the closed SU₂ transport, n=2j. Incorporating
the actual three dimension factors leaves π²(n+1)χ_n(H).
Here we check the symmetric-power character for split eigenvalues,
its fourth-order weighted recurrence, and the exact finite Abel
polynomial with four terminal terms. No global Lorentz restriction
or infinite-series interchange is assumed by these algebraic identities. -/
namespace LQG.SpinFoam.RotationFace
open Lean.Grind
variable {K:Type} [CommRing K]
attribute [local instance] Semiring.natCast

/-- The trace in Sym^n of a diagonal matrix, each magnetic weight once. -/
def diagChar (a b:K) : Nat→K
 | 0=>1
 | n+1=>a^(n+1)+b*diagChar a b n

theorem diag_succ (a b:K) (n:Nat) : diagChar a b (n+1)=a^(n+1)+b*diagChar a b n := rfl

theorem diagonal_gap (a b:K) (n:Nat) :
    (a-b)*diagChar a b n=a^(n+1)-b^(n+1) := by
  induction n with
  | zero=>simp only [diagChar,Semiring.pow_succ,Semiring.pow_zero];grind
  | succ n ih=>
    rw [diagChar,Semiring.pow_succ a (n+1),Semiring.pow_succ b (n+1)]
    calc
      _ = (a-b)*a^(n+1)+b*((a-b)*diagChar a b n) := by grind only
      _ = _ := by rw [ih];grind only

theorem diagonal_rec (a b:K) (n:Nat) :
    diagChar a b (n+2)=(a+b)*diagChar a b (n+1)-(a*b)*diagChar a b n := by
  rw [diag_succ a b (n+1),diag_succ a b n,Semiring.pow_succ a (n+1)]
  grind only

def character (t:K) : Nat→K
 | 0=>1
 | 1=>t
 | n+2=>t*character t (n+1)-character t n

theorem char_step (t:K) (n:Nat) : character t (n+2)=t*character t (n+1)-character t n := rfl

theorem sym_power_character (a b:K) (detOne:a*b=1) (n:Nat) :
    character (a+b) n=diagChar a b n := by
  have H (m:Nat) : character (a+b) m=diagChar a b m ∧ character (a+b) (m+1)=diagChar a b (m+1) := by
    induction m with
    | zero=>
      constructor
      · rfl
      · simp only [character,diagChar,Semiring.pow_succ,Semiring.pow_zero];grind
    | succ m ih=>
      refine ⟨ih.2,?_⟩
      rw [char_step,diagonal_rec,ih.1,ih.2,detOne]
      grind
  exact (H n).1

theorem central_character (a:K) (n:Nat) : diagChar a a n=(n+1:Nat)*a^n := by
  induction n with
  | zero=>simp only [diagChar,Semiring.pow_zero,Semiring.natCast_succ,Semiring.natCast_zero];grind
  | succ n ih=>rw [diagChar,ih,Semiring.pow_succ,Semiring.natCast_succ];grind

def weighted (t:K) (n:Nat) : K := ((n:K)+1)*character t n
def charPrefix (q t:K) : Nat→K
 | 0=>weighted t 0
 | n+1=>charPrefix q t n + weighted t (n+1)*q^(n+1)

theorem weighted_rec (t:K) (n:Nat) :
    weighted t (n+4)-2*t*weighted t (n+3)+(t^2+2)*weighted t (n+2)
      -2*t*weighted t (n+1)+weighted t n=0 := by
  simp only [weighted,Semiring.natCast_succ]
  rw [char_step t (n+2),char_step t (n+1),char_step t n]
  grind only

def kernelDen (q t:K) : K := 1-t*q+q^2

def abelTerminal (q t:K) (n:Nat) : K :=
  weighted t (n+1)+(weighted t (n+2)-2*t*weighted t (n+1))*q+
    (weighted t (n+3)-2*t*weighted t (n+2)+(t^2+2)*weighted t (n+1))*q^2-weighted t n*q^3

/-- Exact finite identity INCLUDING the numerator 1−q² and all
endpoint terms: forgetting the spin multiplicity would instead
give 1/(1−tq+q²), losing the delta concentration. -/
theorem regulated_character_prefix (q t:K) (n:Nat) :
    kernelDen q t^2*charPrefix q t n=1-q^2-q^(n+1)*abelTerminal q t n := by
  induction n with
  | zero=>
    simp only [charPrefix,abelTerminal,weighted,character,kernelDen,Semiring.natCast_succ,Semiring.natCast_zero,
      Semiring.pow_zero,Semiring.pow_succ]
    grind only
  | succ n ih=>
    rw [charPrefix,Semiring.left_distrib,ih,Semiring.pow_succ q (n+1)]
    have E:=weighted_rec t n
    unfold abelTerminal kernelDen
    grind only

theorem rotation_resolvent_constants (q t:K) :
    kernelDen q t=(1-q)^2+q*(2-t) ∧ kernelDen q 2=(1-q)^2 ∧ kernelDen q (-2)=(1+q)^2 := by
  unfold kernelDen;constructor <;> (try constructor) <;> grind

#print axioms sym_power_character
#print axioms central_character
#print axioms weighted_rec
#print axioms regulated_character_prefix
end LQG.SpinFoam.RotationFace
