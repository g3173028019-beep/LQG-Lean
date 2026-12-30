import LQG.Kinematics.ALBarberoFlatBeltrami
import LQG.Kinematics.ALTTKasnerStapleWilson

/-! Finite-strength physical canonical volume translations of the
connection. Four signed pulse settings reconstruct signed extrinsic
curvature and the symmetric full Barbero magnetic tensor from
ordinary traced small plaquettes, not from an open color component. -/
namespace LQG.Kinematics.VolumeKickedWilson
open Lean.Grind
open LQG.Kinematics.BarberoFlatBeltrami (S cof trS)
open LQG.Kinematics.KasnerStapleWilson (V dot plus scale)
variable {R : Type} [CommRing R]

def offset (g z : R) (k:S R) : S R :=
  ⟨g*k.a+z,g*k.b+z,g*k.c+z,g*k.d,g*k.e,g*k.f⟩

/-- Exact nonabelian commutator contribution for A=Gamma+gK+z e:
six entries of cof(gK+zI)−cof(gK). Torsion-free d_Gamma e=0
supplies the geometrical differential step. -/
theorem kicked_curvature (g z : R) (k:S R) :
    let x:=cof (offset g z k); let y:=cof (offset g 0 k)
    x.a-y.a=z*g*(k.b+k.c)+z^2 ∧
    x.b-y.b=z*g*(k.a+k.c)+z^2 ∧
    x.c-y.c=z*g*(k.a+k.b)+z^2 ∧
    x.d-y.d= -z*g*k.d ∧ x.e-y.e= -z*g*k.e ∧ x.f-y.f= -z*g*k.f := by
  dsimp [offset,cof]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind

def Q (g z : R) (b l n : V R) : R :=
  let x:=plus (plus b (scale (g*z) l)) (scale (z^2) n)
  dot x x

/-- b=B_0 n and l=((tr K)I−K)n. This difference cancels *all*
unknown cross contamination from the original magnetic field. -/
theorem four_pulse_signed_shape (g z : R) (b l n : V R) :
    (Q g (2*z) b l n-Q g (-(2*z)) b l n)
      -2*(Q g z b l n-Q g (-z) b l n)=24*g*z^3*dot n l := by
  dsimp [Q,dot,plus,scale]
  grind

theorem four_pulse_signed_curvature (g z : R) (b l n : V R) :
    (Q g (2*z) b l n+Q g (-(2*z)) b l n)
      -(Q g z b l n+Q g (-z) b l n)-30*z^4*dot n n =
      6*z^2*(g^2*dot l l+2*dot n b) := by
  dsimp [Q,dot,plus,scale]
  grind

theorem polarization (a b c : R) :
    (a+2*b+c)-a-c=2*b := by grind

theorem invert_shape_trace (k:S R) :
    ((k.b+k.c)+(k.a+k.c)+(k.a+k.b)) -2*(k.b+k.c)=2*k.a ∧
    ((k.b+k.c)+(k.a+k.c)+(k.a+k.b)) -2*(k.a+k.c)=2*k.b ∧
    ((k.b+k.c)+(k.a+k.c)+(k.a+k.b)) -2*(k.a+k.b)=2*k.c := by
  refine ⟨?_,?_,?_⟩ <;> grind

#print axioms kicked_curvature
#print axioms four_pulse_signed_shape
#print axioms four_pulse_signed_curvature
end LQG.Kinematics.VolumeKickedWilson
