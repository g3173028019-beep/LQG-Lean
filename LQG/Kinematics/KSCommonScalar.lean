import Std.Tactic

/-! Native algebra for the common fixed-ℏ polarized Hamiltonian and
H-H sampling prescription. Fourier zeroes and continuum existence are
qualified in the accompanying analysis. -/
namespace LQG.Kinematics.KS.CommonScalar
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Different smearings of each electric component force every local
weight derivative separately, even before any trace is calculated.
Here mᵢ=1+2∂_{log pᵢ} log σ. -/
theorem drift_forces (a b c : R) (h₁:b+c=0) (h₂:a+c=0) (h₃:a+b=0) :
    2*a=0 ∧ 2*b=0 ∧ 2*c=0 := by
  constructor
  · grind
  constructor <;> grind

/-- Product rule for the symmetric midpoint derivative of
t(p) v_i v_j, conjugated by the electric density. The last three
terms become +1,-2,+1 in units t/(16 p_i p_j). -/
theorem mixed_half_order (t pi pj f fi fj fij : R) :
    (16*pi*pj*fij-4*pi*fi-4*pj*fj+f)*t+
    (4*pi*fi-f)*t+(4*pj*fj-f)*t+t*f=16*pi*pj*t*fij := by grind

/-- For σ=1/V the entire I,J dependence drops but the A term has a
different coefficient than for the area-weighted commutator alone. -/
theorem single_measure_trace (a i j c : R) :
    2*(c-2*a-i)-(-a)-(a-i-j)-(a-i+j)=2*c-5*a := by grind

/-- x=2d₁, y=4d₂. Consistency and cancellation force only two possible
two-offset stencils over the real numbers. -/
theorem two_stencil (x y : R) (hc:x+y=1) (hm:x^2+y^2=5) :
    2*(x-2)*(x+1)=0 := by grind

theorem near_far_cert :
    2*((4:Int)+2*(-1))=4 ∧
    4*(4^2+(2*(-1:Int))^2)=5*16 ∧
    (4:Int)^2+(-1)^2=17 := by decide

/-- The exact two signed Fourier multipliers up to the common sin/h.
The unwanted solution has a second zero at cos θ=1/2. -/
theorem symbols (c : R) :
    (2-1*c=2-c) ∧ (-1+2*c=2*c-1) := by constructor <;> grind

end LQG.Kinematics.KS.CommonScalar
