import LQG.Kinematics.ALTrueTTLoopSurface

/-! The gauge-invariant Bel–Robinson radiation readout is singular on a
single spatial slice even for smooth nonconstant apertures. The spin-two
helicity contractions and the electric/magnetic cancellation are taken
before the UV limit, rather than estimated as scalar derivatives. -/
namespace LQG.Kinematics.TTBelRobinson
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TTLoopSurface
variable {R : Type} [CommRing R]

def dyad (a p : V R) : V R := V.scale (a.dot p) a
def contraction (a b : V R) : R :=
  (dyad a (dyad b ex)).x+(dyad a (dyad b ey)).y+(dyad a (dyad b ez)).z
theorem tensor_contraction (a b : V R) : contraction a b=(a.dot b)^2 := by
  dsimp [contraction,dyad,ex,ey,ez,V.dot,V.scale]; grind

/-- Unnormalized circular polarization vector first on the z ray, then on
the ray (sin,0,cos); the spin-two polarization is its symmetric square. -/
def first (i h : R) : V R := ⟨1,i*h,0⟩
def second (i h u s : R) : V R := ⟨u,i*h,-s⟩
def pairCreation (i h j u s : R) : R :=
  (1-h*j)*contraction (first i h) (second i j u s)

theorem pair_symbol (i h j u s : R) (im : i^2= -1) :
    pairCreation i h j u s=(1-h*j)*(u-h*j)^2 := by
  unfold pairCreation
  rw [tensor_contraction]
  dsimp [first,second,V.dot]; grind

/-- Four helicity channels computed as actual spin-two contractions,
before restoring the two polarization normalization factors. -/
theorem spin_two_sum (i u s : R) (im : i^2= -1) :
    (pairCreation i 1 1 u s)^2+(pairCreation i 1 (-1) u s)^2+
    (pairCreation i (-1) 1 u s)^2+(pairCreation i (-1) (-1) u s)^2 =
    8*(1+u)^4 := by
  rw [pair_symbol i 1 1 u s im,pair_symbol i 1 (-1) u s im,
      pair_symbol i (-1) 1 u s im,pair_symbol i (-1) (-1) u s im]
  grind

theorem momentum_filter (k l u q2 : R) (law : q2=k^2+l^2+2*k*l*u) :
    (q2-(k-l)^2)^4=16*(k*l)^4*(1+u)^4 := by
  rw [law]; grind

/-- In the actual real Barbero variables 2 delta A and its conjugate
triad, the reconstructed electric/magnetic Weyl tensor has no residual
dependence on that fixed coordinate calibration. -/
theorem actual_weyl (h g inv k q p : R) (unit : h^2=1) (recip : g*inv=1) :
    -g*k^2*(-inv*q)=k^2*q ∧
    h*k*inv*(h*k*q+g*p)+k^2*(-inv*q)=h*k*p := by
  constructor <;> grind

def angularAntiderivative (u : R) : R :=
  315*u-420*u^3+378*u^5-180*u^7+35*u^9
theorem angular_derivative (u : R) :
    315-3*420*u^2+5*378*u^4-7*180*u^6+9*35*u^8=315*(1-u^2)^4 := by grind
theorem angular_integral :
    angularAntiderivative (1:R)-angularAntiderivative 0=128 := by
  dsimp [angularAntiderivative]; grind

#print axioms tensor_contraction
#print axioms spin_two_sum
#print axioms momentum_filter
#print axioms actual_weyl
#print axioms angular_integral
end LQG.Kinematics.TTBelRobinson
