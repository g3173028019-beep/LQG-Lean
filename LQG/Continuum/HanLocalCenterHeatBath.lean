import Std
/-! Finite ingredients for the signed physical center-bit heat bath.
Use the complex-entry trace estimate in any spin dimension; do not
pay a linear-in-rapidity error for a real trace at its maximum. Even
face incidence cancels the signed Casimir-cut phase on every link
center orbit. -/
namespace LQG.Continuum.LocalCenterHeat
open Lean.Grind Std
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure Entry (R:Type) where
 x:R
 y:R
structure PairE (R:Type) where
 a:Entry R
 b:Entry R
def realPair (p:PairE R):R:=p.a.x*p.b.x-p.a.y*p.b.y
def sizePair (p:PairE R):R:=p.a.x^2+p.a.y^2+p.b.x^2+p.b.y^2
def traceCross : List (PairE R) → R
 | []=>0
 | c::s=>realPair c+traceCross s
def traceSize : List (PairE R) → R
 | []=>0
 | c::s=>sizePair c+traceSize s
theorem finite_trace_cross (s:List (PairE R)):0≤traceSize s+2*traceCross s:=by
 induction s with
 | nil=>simp only [traceSize,traceCross];grind
 | cons c s ih=>
   have a:0≤(c.a.x+c.b.x)^2:=OrderedRing.sq_nonneg
   have b:0≤(c.a.y-c.b.y)^2:=OrderedRing.sq_nonneg
   simp only [traceSize,traceCross,realPair,sizePair];grind
/-- Entries are (I-A)_ij and (I-B)_ji. The two Frobenius bounds are
automatic for contractions and the displayed trace identity is the
expansion of (I-A)(I-B). Uses the independently verified finite sum. -/
theorem product_loss (s:List (PairE R))(a b c:R)
 (hs:traceSize s≤2*(a+b))(tr:c=a+b-traceCross s):
 c≤2*(a+b):=by have Z:=finite_trace_cross s;grind
theorem excited_casimir (n:R)(h:2≤n):(n+2)^2≤2*n*(n+2):=by
 have H:=OrderedRing.mul_nonneg (show 0≤n-2 by grind) (show 0≤n+2 by grind);grind
/-- Replacing each genuine occupation factor z∈[-1,1] loses at most
its signed deficiency 1-z, even if some high-spin rows are negative. -/
def amplitude:List R→R|[]=>1|z::s=>z*amplitude s
def missing:List R→R|[]=>0|z::s=>1-z+missing s
theorem product_error (s:List R)(good:∀x∈s,-1≤x ∧ x≤1):
 -1≤amplitude s ∧ amplitude s≤1 ∧ 1-amplitude s≤missing s:=by
 induction s with
 | nil=>simp [amplitude,missing];grind
 | cons z s ih=>
   obtain ⟨lo,hi⟩:=good z (by simp)
   obtain ⟨L,H,M⟩:=ih (fun x hx=>good x (by simp [hx]))
   have a:=OrderedRing.mul_nonneg (show 0≤1-z by grind) (show 0≤1-amplitude s by grind)
   have b:=OrderedRing.mul_nonneg (show 0≤1+z by grind) (show 0≤1+amplitude s by grind)
   have c:=OrderedRing.mul_nonneg (show 0≤1-z by grind) (show 0≤1+amplitude s by grind)
   have d:=OrderedRing.mul_nonneg (show 0≤1+z by grind) (show 0≤1-amplitude s by grind)
   simp only [amplitude,missing];grind
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_even (c:R)(sign:c^2=1)(n:Nat):c^(2*n)=1:=by
 induction n with
 | zero=>simp [Semiring.pow_zero]
 | succ n ih=>
   rw [show 2*(n+1)=2*n+2 by omega,Semiring.pow_add,ih,sign];grind
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem flip_same_phase (s:R)(sg:s^2=1)(k l n:Nat)(card:k+l=2*n):s^k=s^l:=by
 have A:=phase_even s sg n
 have B:=phase_even s sg k
 rw [←card,Semiring.pow_add] at A
 rw [show 2*k=k+k by omega,Semiring.pow_add] at B
 calc s^k=s^k*(s^k*s^l):=by rw [A];grind
      _=(s^k*s^k)*s^l:=by grind
      _=_:=by rw [B];grind
/-- q^6 is the limiting isolated six-face defect weight. No positivity
of the whole vacuum is used: if a is local variation on {k>0}, the
flip Ward relation imposes a ≥ q^6/(1+q^6) up to the residual. -/
theorem star_not_empty (r a p b e:R)(rp:0≤r)(outside:1-a≤p)
 (measured:b≤a)(ward:r*p≤b+e):r≤(1+r)*a+e:=by
 have P:=OrderedRing.mul_nonneg rp (show 0≤p-(1-a) by grind);grind
#print axioms finite_trace_cross
#print axioms product_error
#print axioms flip_same_phase
#print axioms star_not_empty
end LQG.Continuum.LocalCenterHeat
