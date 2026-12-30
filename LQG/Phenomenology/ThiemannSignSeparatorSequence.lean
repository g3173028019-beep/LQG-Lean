import Std
/-! Exact coefficients of the separating state in the arbitrary
negative-order tape; not an example truncated in the number of levels.
The Mellin/Beta interpolation and entire-function uniqueness are proved
analytically in the accompanying file. -/
namespace LQG.Phenomenology.TRSignSeparatorSequence
open Std Lean.Grind
variable {R:Type} [Field R]

def index : Nat→R
| 0=>0
| n+1=>index n+1

def rising (x:R):Nat→R
| 0=>1
| n+1=>rising x n*(x+(index n:R))

/-- Cleared c_j/((-1)^j √(b+2j)) numerator and denominator. -/
def top (b d:R)(n:Nat):R :=rising b n*rising (1-d) n
def bot (b d:R)(n:Nat):R :=rising 1 n*rising (b+d) n

theorem step_top (b d:R) (n:Nat):
    top b d (n+1)=top b d n*((index n:R)+b)*((index n:R)+1-d):=by
  unfold top;rw [rising,rising];grind

theorem step_bot (b d:R) (n:Nat):
    bot b d (n+1)=bot b d n*((index n:R)+1)*((index n:R)+b+d):=by
  unfold bot;rw [rising,rising];grind

/-- The Beta-square is partitioned in two triangles, yielding the
paired Cauchy fractions for x=(b-z)/2, y=(b+z)/2. -/
theorem beta_pair (n b x y z:R)(X:x+n≠0)(Y:y+n≠0)
    (sx:2*x=b-z)(sy:2*y=b+z):
    (1/(x+n)+1/(y+n))*((b+2*n)*(b+2*n)-z*z)=4*(b+2*n):=by
  have a:=Field.div_mul_cancel (x:=(1:R)) X
  have c:=Field.div_mul_cancel (x:=(1:R)) Y
  grind

/-- The exact mass ratio |c_(j+1)|²/|c_j|² has 1+(1-4d)/j
as first variation, so the d=1/2 harmonic borderline is not shifted
by the bound-state normalizations. We compute the actual first jets via
unit reciprocal-index formal coordinate t. -/
def jmul (a b:R×R):R×R:=(a.1*b.1,a.1*b.2+a.2*b.1)
def jprod (a b c:R×R):R×R:=jmul a (jmul (jmul b b) (jmul c c))

theorem first_ratio (b d:R):
    jprod (2,b+2) (1,b) (1,1-d)=
    jmul (1,1-4*d) (jprod (2,b) (1,1) (1,b+d)):=by
  unfold jprod jmul
  apply Prod.ext <;> dsimp <;> grind

end LQG.Phenomenology.TRSignSeparatorSequence
#print axioms LQG.Phenomenology.TRSignSeparatorSequence.step_top
#print axioms LQG.Phenomenology.TRSignSeparatorSequence.beta_pair
