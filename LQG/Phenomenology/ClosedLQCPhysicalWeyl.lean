import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCPhysicalWeyl

/-! Original APSV k=1 physical-frequency Jacobi Weyl law: exact finite
normalization, rank-one edge quadratic identities and scale arithmetic.
The infinite spectral bracketing and asymptotic integrals are analytic
in the companion packet. -/

section Field
variable {R : Type} [Field R]

/-- Exact large-v edge coefficient before the B change of density. -/
theorem edge_pair_sum (c v:R) :
    c*(v+2)+c*(v-2)=2*c*v := by grind

/-- Weighted difference to unweighted Jacobi difference, with arbitrary
square-root density weights encoded by the actual inverse weights s,t. -/
theorem pair_density_conjugation (c s t u v:R) :
    c*(t*v-s*u)^2 =
      (c*s*t)*(v-u)^2 + c*(s*s-s*t)*u*u
        +c*(t*t-s*t)*v*v := by grind

/-- Cutting a path into two blocks removes exactly the joining edge. -/
theorem cut_path_rank_one (a b c u v w z:R) :
    a*(v-u)^2+b*(w-v)^2+c*(z-w)^2
     -(a*(v-u)^2+c*(z-w)^2)=b*(w-v)^2 := by grind

/-- v=4n+offset, leading v² coefficient 3πG/4 becomes
12πG on the n lattice. Denominator-cleared normalization. -/
theorem aps_kinetic_normalization (c A:R) (h:4*c=3*A) :
    16*c=12*A := by grind

/-- Leading B(v)~K/v and exact C(v)=3πKG(v+2)/4. -/
theorem edge_density_leading (K A c:R) (h:4*c=3*K*A) :
    16*c=12*K*A := by grind

/-- The two phase-space log constants: kinetic scale v~omega, upper
curvature scale v~omega^(3/2). -/
theorem logarithmic_window :
    (3:Rat)/2 - 1=1/2 := by decide +kernel

/-- Curvature factor after v=4n and taking the 3/2 power; the b^{3/2}
coefficient is 16 times the v-normalized coefficient. -/
theorem curvature_scale_power (b p B:R)
    (hb:b*b*b=B) (hp:p*p=16*16*B) :
    p*p=256*b*b*b := by grind

/-- Source K²=8/(27 sqrt 3) and ell0³=16π² imply the exact rational
factor 3/16 in beta, with radicals eliminated algebraically. -/
theorem beta_rational_factor :
    (16:Rat)/(96*(8/9))=3/16 := by decide +kernel

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem cutting_decreases_form (a b c u v w z:R) (hb:0≤b) :
    a*(v-u)^2+c*(z-w)^2 ≤
      a*(v-u)^2+b*(w-v)^2+c*(z-w)^2 := by
  have hs:0≤(w-v)*(w-v) := by
    by_cases h:0≤w-v
    · exact OrderedRing.mul_nonneg h h
    · have hh:0≤v-w := by grind
      have hg:=OrderedRing.mul_nonneg hh hh
      grind
  have hp:=OrderedRing.mul_nonneg hb hs
  grind

end OrderedField

end LQG.Phenomenology.ClosedLQCPhysicalWeyl
