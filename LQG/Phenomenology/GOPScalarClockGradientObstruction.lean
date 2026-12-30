import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockGradientObstruction

/-!
Finite algebra for the exact two-vertex local commutator and concentration
bounds. The Hilbert-space estimates and no-concentration theorem are proved
analytically in the companion note, not claimed as Lean spectral results.
-/

section Field
variable {R : Type} [Field R]

/-- Vertex clock difference when all other-site operators commute with B. -/
theorem local_difference_commutator (Cj1Bj BjCj1 CjBj BjCj : R)
    (h : Cj1Bj=BjCj1) :
    (Cj1Bj-CjBj)-(BjCj1-BjCj)=-(CjBj-BjCj) := by grind

/-- Affine mass and deficit shifts cancel from the same-site commutator. -/
theorem affine_commutator (r b c z Jb bJ : R) :
    (r-b*c)*z+b*Jb-((r-b*c)*z+b*bJ) = b*(Jb-bJ) := by grind

/-- At each edge the diagonal difference multiplies the translated state. -/
theorem potential_shift_edge (V0 V1 chi psi1 : R) :
    V0*(chi*psi1)-chi*(V1*psi1)=chi*(V0-V1)*psi1 := by grind

/-- Exact finite row of [K,chi S], where K=a(S+S*-2).
    The middle-site terms cancel and only two cutoff differences remain. -/
theorem kinetic_cutoff_commutator (a cm c0 cp p0 p1 p2 : R) :
    a*(cp*p2+cm*p0-2*c0*p1)-c0*a*(p2+p0-2*p1)
      = a*((cp-c0)*p2+(cm-c0)*p0) := by grind

theorem kinetic_cutoff_locally_constant (a c p0 p1 p2 : R) :
    a*(c*p2+c*p0-2*c*p1)-c*a*(p2+p0-2*p1)=0 := by grind

/-- Inverse-square increment numerator: leading gradient 2 s d,
    with exact remainder d². This is a denominator-cleared finite identity. -/
theorem inverse_square_increment_numerator (s d : R) :
    (s+d)*(s+d)-s*s=d*(2*s+d) := by grind

end Field

/-- Explicit source-type fixed mesh ratio, not a physical best-fit choice. -/
theorem fixed_mesh_example :
    (4:Rat)/5 * (2/10) / 3 = 4/75 := by decide +kernel

/-- Duhamel test at t=1/M: eta>=kappa/(4M). -/
theorem unit_time_constant :
    ((1:Rat)/5)/(2+2*((1:Rat)/5)*5)=1/20 := by decide +kernel

/-- Square of the explicit window-probability lower-bound coefficient. -/
theorem window_probability_coefficient :
    ((1:Rat)/16)*((1:Rat)/16)=1/256 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockGradientObstruction
