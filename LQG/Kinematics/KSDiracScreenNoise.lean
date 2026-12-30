import LQG.Kinematics.WilsonTwoPetalMatrix
import LQG.Kinematics.WilsonPetalOrientation

/-! Actual Weyl particle-hole current matrix, Ward contraction and
closed spherical flux needed by the Holst-Dirac optical pointer. -/
namespace LQG.Kinematics.KS.DiracScreenNoise
open Lean.Grind
open LQG.Kinematics.TwoPetal
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

/-- Rotate a rest-frame momentum about the measurement z axis to the
xz plane. P± are twice the actual two helicity projectors. -/
def sigma (s c : R) : M R := ⟨c,s,s,-c⟩
def sigZ : M R := ⟨1,0,0,-1⟩
def pPlus (s c : R) := M.eye.add (sigma s c)
def pMinus (s c : R) := M.eye.sub (sigma s c)
theorem pair_current (s c : R) (h:s^2+c^2=1) :
    ((((pPlus s c).prod sigZ).prod (pMinus s c)).prod sigZ).tr=4*s^2 := by
  dsimp [pPlus,pMinus,sigma,sigZ,M.tr,M.prod,M.add,M.sub,M.eye]; grind

/-- Spatial block of the massless axial Wightman spectral tensor,
up to theta-functions and the common C=1/(6π) phase-space factor. -/
def spectral (omega : R) (k v : V R) :=
  (omega^2-k.dot k)*(v.dot v)+(k.dot v)^2
theorem closed_longitudinal (omega f : R) (k : V R) :
    spectral omega k (V.scale f k)=omega^2*f^2*(k.dot k) := by
  dsimp [spectral,V.dot,V.scale]; grind
theorem plane_readout (omega z x y p : R) :
    spectral omega (⟨0,0,z⟩ : V R) ⟨x,y,p⟩
      =omega^2*p^2+(omega^2-z^2)*(x^2+y^2) := by
  dsimp [spectral,V.dot]; grind

/-- Primitive of the squared *actual sphere Fourier transform*,
after differentiation and clearing 2x². -/
theorem sphere_primitive (x s c : R) (h:s^2+c^2=1) :
    x^2*(1+c^2-s^2)-4*x*s*c+2*s^2=2*(s-x*c)^2 := by grind

/-- Angular weight of the rotation-current sphere in the Fourier
direction: for a dipole direction split off longitudinal projection.
a,t are Fourier coefficients j0−j1/x, j1/x respectively. -/
theorem rotation_split (omega k a t p q : R) :
    spectral omega (⟨0,0,k⟩ : V R) ⟨a*p,0,2*t*q⟩
     =(omega^2-k^2)*a^2*p^2+4*omega^2*t^2*q^2 := by
  dsimp [spectral,V.dot]; grind

end LQG.Kinematics.KS.DiracScreenNoise
