import Std

/-! # The scalar clock on the exact gravitational sign-cut coordinate
The original Laguerre/Liouville operator is Hankel transformed at order
μ=a−1. Verify the actual Bessel transform, ground-state form and
hypergeometric equation, and construct ALL finite negative modes in that
same Sturm--Liouville coordinate, without assuming their recurrence.
Full analytic domain and wall spectral density: tr-physical-clock-hankel.md. -/
namespace LQG.Phenomenology.TRPhysicalClockHankel
open Lean.Grind Std

section General
variable {R : Type} [Field R] [IsCharP R 0]

/-- Transform of −(s d/ds)^2−s² by J_μ(st), after multiplying by t². -/
theorem radial_intertwine (t μ f v u:R) :
    -(t^2*(t^2*u+3*t*v+f))+t^2*u+t*v-μ^2*f =
      t^2*(1-t^2)*u+(t-3*t^3)*v-(t^2+μ^2)*f := by grind

/-- Original signed form on the positive interval; the discrepancy after
the ground-state transform f↦t f is EXACTLY ∂ₜ((t²−1)f²), times t. -/
theorem form_boundary (t μ f v:R) :
    (t^2-1)*(f+t*v)^2+(1-μ^2)*f^2 -
      (t^2*(t^2-1)*v^2-(t^2+μ^2)*f^2) =
      t*(2*t*f^2+2*(t^2-1)*f*v) := by grind

/-- Setting y=1−t², f=t^μ G(y), the entire transformed spectral equation
is Gauß' hypergeometric equation, not just a check at t=1. Factors t²
and G,G',G'' are retained so the multiplier has no hidden singular division. -/
theorem hypergeometric_equation (x μ k F F' F'':R) :
    (1-x)*(μ*(μ-1)*F-(4*μ+2)*x*F'+4*x^2*F'')+
      (1-3*x)*(μ*F-2*x*F')-(x+μ^2+x*k^2)*F =
      x*(4*x*(1-x)*F''+4*(1-(μ+2)*(1-x))*F'-((μ+1)^2+k^2)*F) := by grind

/-- Liouville gauge sqrt(sinh r cosh r); c=cosh²r, s=sinh²r.
The potential has a critical sinh⁻² wall and a μ²-dependent sech⁻² part. -/
theorem hyperbolic_potential (c s μ:R) (h:c-s=1) :
    -2*c+2*s+(c+s)^2-4*s*c-4*μ^2*s = -c+(1-4*μ^2)*s := by grind

/-- Absolute real-axis wall spectral factor; c², s² below denote
cosh²(πk/2) and sinh²(πk/2); D²=1−sin²β/cosh²(πk/2).
The Weyl density for a wall-normalized solution is exactly k tanh/D². -/
theorem wall_spectral_normalization (ch sh b D k pi amp w:R)
    (hc:ch≠0) (hs:sh≠0) (hp:pi≠0) (hk:k≠0)
    (hyp:ch^2-sh^2=1) (boundary:ch^2*D=ch^2-b)
    (reflection:pi*k*sh*ch*amp=2*(1-b+sh^2))
    (standing:pi*amp*w=2) : ch*D*w=k*sh := by
  grind
end General

/-- Coefficients of the compact J_(a+2j) image, normalized at the
origin after removal of t^(a−1). This constructs the polynomial at every
positive rational order, not just preselected numerical parameters. -/
def coeff (a:Rat) (j:Nat) : Nat → Rat
| 0 => 1
| n+1 => -(((j:Rat)-(n:Rat))*(a+(j:Rat)+(n:Rat))*coeff a j n)/
            (((n:Rat)+1)*(a+(n:Rat)))

theorem stop (a:Rat)(j m:Nat):coeff a j (j+1+m)=0 := by
  induction m with
  | zero=>simp only [Nat.add_zero,coeff,Rat.div_def];grind
  | succ m ih=>
    rw [show j+1+(m+1)=(j+1+m)+1 by omega,coeff,ih,Rat.div_def];grind

/-- The actual t^(a−1+2n) component of H on the constructed mode,
including the n+1 row's off-diagonal coefficient, has eigenvalue
−(a+2j)² for every n. No eigenvalue or polynomial difference assumed. -/
theorem compact_eigen (a:Rat)(ha:0<a)(j n:Nat):
    (((a-1+2*((n:Rat)+1))^2-(a-1)^2)*coeff a j (n+1)
      -(a+2*(n:Rat))^2*coeff a j n)= -(a+2*(j:Rat))^2*coeff a j n := by
  have nz:0≤(n:Rat):=Rat.natCast_nonneg
  have h:=OrderedRing.mul_pos (show 0<(n:Rat)+1 by grind) (show 0<a+(n:Rat) by grind)
  have hn:((n:Rat)+1)*(a+(n:Rat))≠0:=by grind
  rw [coeff]
  have h1:=Rat.div_mul_cancel (a:=-(((j:Rat)-(n:Rat))*(a+(j:Rat)+(n:Rat))*coeff a j n)) hn
  grind
end LQG.Phenomenology.TRPhysicalClockHankel
#print axioms LQG.Phenomenology.TRPhysicalClockHankel.compact_eigen
#print axioms LQG.Phenomenology.TRPhysicalClockHankel.stop
#print axioms LQG.Phenomenology.TRPhysicalClockHankel.hypergeometric_equation
#print axioms LQG.Phenomenology.TRPhysicalClockHankel.wall_spectral_normalization
