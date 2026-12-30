import Std
/-! Two real de Sitter walls of a true positive spectral packet impose one
complex moment, not two independent constraints. Separately this checks a
quantitative variational bound for the single-clock mLQC-I form ground,
using exact central-binomial coefficients of its two-site trial state.
The associated compact form operator is not the underlying volume POVM.
-/
namespace LQG.Phenomenology.TRVolumeFormBounds
open Std Lean.Grind
variable {R:Type} [Field R]

/-- pos, neg are exp(±πk/2); sh,ch the corresponding hyperbolic functions.
The true packet factor cancels the positive-k Stone denominator exactly.
At the two wall frequencies ±iπ/2 its even derivatives have the same
single real weight k sh ch, with nonzero extension-dependent phases. -/
theorem reduce_wall_moments (i s c k sh ch pos neg:R)
    (even:pos+neg=2*ch)(odd:pos-neg=2*sh):
    let E:= -s*k*sh-i*c*k*ch
    let reflected:= -s*k*sh+i*c*k*ch
    E*pos+reflected*neg= -2*(s+i*c)*k*sh*ch ∧
      E*neg+reflected*pos= -2*(s-i*c)*k*sh*ch:=by
  dsimp only
  constructor <;> grind

/-- The elementary update proves binom(2m,m)^2/16^m ≤1/(3m+1) by induction,
with slack exactly m in the cross-multiplied update; no Stirling constant
is needed for the variational upper bound. -/
theorem central_bound_update (m:R) :
    (2*m+2)*(2*m+2)*(3*m+1)-(2*m+1)*(2*m+1)*(3*m+4)=m:=by grind

def central : Nat→Rat
| 0=>1
| m+1=>central m * (((2*m+1:Nat):Rat)/((2*m+2:Nat):Rat))

/-- The actual normalized ψ+ contribution n pₙ (ψ+ norm P=7/8). -/
def contribution (n:Nat):Rat:=
  if n==0 then 0 else if n==1 then 25/42 else if n==2 then 2*121/336 else
  let m:Nat:=(n+2)/2
  let q:Rat:=m
  let r:Rat:=if n%2==0 then 12*(q-1)/((2*q-3)*(2*q-1)) else 6/(2*q-3)
  (central m)^2 * r^2 / 42

theorem first_eleven_exact :
    ((List.range 12).map contribution).sum=5353055/3670016:=by decide +kernel

/-- Tail n≥12 is bounded by 2/567 in units of n. Four n units per |ν|. -/
theorem full_upper_rational :
    4*((5353055/3670016:Rat)+2/567)=434646031/74317824:=by decide +kernel

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- u,v are the first two geometric tails Pr(n>1),Pr(n>2); rho=√17.
Bound applies to every normalized physical state of this vertical sector. -/
theorem lower_from_true_detectors (rho u v E:R)
    (first:1≤4*u)(next:13-3*rho≤32*v)(mean:4*(1+u+v)≤E):
    53-3*rho≤8*E:=by grind
end
end LQG.Phenomenology.TRVolumeFormBounds
#print axioms LQG.Phenomenology.TRVolumeFormBounds.reduce_wall_moments
#print axioms LQG.Phenomenology.TRVolumeFormBounds.central_bound_update
#print axioms LQG.Phenomenology.TRVolumeFormBounds.first_eleven_exact
#print axioms LQG.Phenomenology.TRVolumeFormBounds.lower_from_true_detectors
