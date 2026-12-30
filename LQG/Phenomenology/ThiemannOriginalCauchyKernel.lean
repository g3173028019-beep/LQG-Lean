import Std

/-! # The original signed Cauchy response versus the positive clock propagator
The two distinct hyperbolic images contribute the literal negative orders
a+2j. They cancel in the signed wave only within its genuine convergence
strip. The *positive* cosine images, however, have a removable singularity
where that strip ends and continue through it. The proof below checks
finite towers with their real tail and the continued image numerator,
including the value on the would-be pole. The Bessel and Fourier limits,
domains and original-site extraction are in tr-original-cauchy-kernel.md. -/
namespace LQG.Phenomenology.TROriginalCauchy
open Lean.Grind Std
variable {R:Type} [Field R]

def inc (a:R) : Nat → R
  | 0 => a
  | n+1 => inc a n + 2

def tower (r a:R) : Nat → R
  | 0 => 0
  | n+1 => tower r a n + inc a n*r^n

/-- Exact n-term sum of the genuine successive orders, including the
uncancelled highest-lattice-factor r^n at a finite truncation. -/
theorem partial_series (a r:R) (n:Nat) :
    (1-r)^2*tower r a n = a+(2-a)*r - r^n*(inc a n+(2-inc a n)*r) := by
  induction n with
  | zero => simp [tower,inc] <;> grind
  | succ n ih => simp only [tower,inc,Semiring.pow_succ]; grind

def clockTower (r u v A B a:R) : Nat → R
  | 0 => 0
  | n+1 => clockTower r u v A B a n + inc a n*r^n*(A*u^n+B*v^n)

/-- The opposite clock exponentials split the actual full tower into
the two d'Alembert images S±t before taking any infinite limit. -/
theorem actual_clock_split (r u v A B a:R) (n:Nat) :
    clockTower r u v A B a n = A*tower (r*u) a n + B*tower (r*v) a n := by
  induction n with
  | zero => simp [clockTower,tower] <;> grind
  | succ n ih => simp only [clockTower,tower,ih,CommSemiring.mul_pow]; grind

/-- After clearing (1−q²)^2, q=e^(−s),v=e^(−as); the s<0
image reflects to order offset 2−a, including the zero-weight endpoint. -/
def numerator (q v a:R) : R := q*(1+q)^2-2*v*(a+(2-a)*q^2)

theorem reflect (q x v w a:R) (inv:q*x=1) (comp:v*w=q^2) (nv:v≠0) :
    v*q^4*numerator x (1/v) a = v*numerator q w (2-a) := by
  have h:=Field.div_mul_cancel (x:=(1:R)) nv
  simp only [numerator]; grind

/-- The actual q^a has Taylor remainder t h³, q=1−h. No value of
t is assumed: division by (1−q²)^2 leaves the finite limit
(2a²−4a+1)/4, *not* either of the divergent uncancelled terms. -/
theorem removable (a h v t b:R) (coef:2*b=a*(a-1))
    (jet:v=1-a*h+b*h^2+t*h^3) :
    numerator (1-h) v a = h^2*(2*a^2-4*a+1) + h^3*(
      -1+2*(2-a)*a^2-2*(2-a)*b*h-2*t*(2-2*(2-a)*h+(2-a)*h^2)) := by
  unfold numerator; grind

end LQG.Phenomenology.TROriginalCauchy
#print axioms LQG.Phenomenology.TROriginalCauchy.partial_series
#print axioms LQG.Phenomenology.TROriginalCauchy.actual_clock_split
#print axioms LQG.Phenomenology.TROriginalCauchy.reflect
#print axioms LQG.Phenomenology.TROriginalCauchy.removable
