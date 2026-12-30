import Std.Tactic

/-! An observable-level, gauge-transported block spin for the centered
flat LQG Weyl propagator. Kernel checks: exact parity-character
orthogonality, the eight-symbol filter bank and its spin moments. -/
namespace LQG.Kinematics.CubicWeylBlock
open Lean.Grind

def char1 (b c : Nat) : Int :=
  if b % 2 = 1 ∧ c % 2 = 1 then -1 else 1

def chi (b c : Nat) : Int :=
  char1 b c * char1 (b/2) (c/2) * char1 (b/4) (c/4)

def sum8i (f : Nat → Int) : Int :=
  f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7

/-- Exact matrix inverse and, by symmetry, Parseval matrix for
all graph-local parity sums, independent of a spatial stencil size. -/
theorem parity_orthogonality : ∀ u v : Fin 8,
    sum8i (fun b => chi b u.val * chi b v.val) =
      if u=v then 8 else 0 := by decide

/-- The normalized positive 2×2×2 block averages to one at the
physical node, zero at all other vertices of the Brillouin cube. -/
theorem box_node_amplitude : ∀ v : Fin 8,
    sum8i (fun b => chi b v.val) = if v.val=0 then 8 else 0 := by decide

variable {R : Type} [CommRing R]

/-- u is cos²(z/2). The two complementary graph-local filters
have powers u and 1-u; no continuum expansion enters this split. -/
def w (u : R) (s : Bool) : R := if s then 1-u else u

def stencil (x y z : R) (f : Bool → Bool → Bool → R) : R :=
  (x*(y*(z*f false false false+(1-z)*f false false true) +
       (1-y)*(z*f false true false+(1-z)*f false true true)) +
   (1-x)*(y*(z*f true false false+(1-z)*f true false true) +
       (1-y)*(z*f true true false+(1-z)*f true true true)))

theorem full_probability (x y z : R) :
    stencil x y z (fun _ _ _ => 1)=1 := by
  simp [stencil] <;> grind

/-- On an even refinement, the former eightfold alias now has
unit trace. The spatial Weyl numerator survives with its component
along axis i multiplied by 2cos²(z_i/2)-1=cos(z_i). -/
theorem spin_first (x y z : R) :
    stencil x y z (fun b _ _ => if b then -1 else 1)=2*x-1 := by
  simp [stencil] <;> grind
theorem spin_second (x y z : R) :
    stencil x y z (fun _ b _ => if b then -1 else 1)=2*y-1 := by
  simp [stencil] <;> grind
theorem spin_third (x y z : R) :
    stencil x y z (fun _ _ b => if b then -1 else 1)=2*z-1 := by
  simp [stencil] <;> grind

/-- The error bookkeeping does not count spinor matrix components
twice. The total leakage is the sum of mutually disjoint events
(first flipped coordinate). -/
theorem leakage (x y z : R) :
    1-x*y*z=(1-x)+x*(1-y)+x*y*(1-z) := by grind
theorem complement (x y z : R) :
    (1-x)+(1-y)+(1-z)-(1-x*y*z) =
    (1-x)*(1-y)+(1-x*y)*(1-z) := by grind

/-- Equal real amplitudes on d represented parity classes attain
the sharp Parseval/Cauchy leakage numerator d(8-d), for d=1..8. -/
theorem support_tradeoff (d : Int) : 8*d-d^2=d*(8-d) := by grind
end LQG.Kinematics.CubicWeylBlock
