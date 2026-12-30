import Std.Tactic

/-! Direct polar Schwarzschild master + conjugate momentum from same-slice
triad and signed extrinsic data. Exact intrinsic gauge, scalar constraint
and symplectic-normalization coefficients. -/
namespace LQG.Kinematics.SchwarzschildPolarGeometry
open Lean.Grind
variable {R : Type} [CommRing R]
def f (u : R) := 1-2*u
def D (n u : R) := n+3*u
def ell (n : R) := 2*(n+1)
def cnum (n u : R) := (n+1)*D n u-3*u*f u

/-- Normalized numerator 2D of the intrinsic Zerilli bracket. Here
a=f² h_rr, b=r f K', j=f j_r/r. No G' or j_r' remains. -/
def M (n u k g a b j : R) :=
  D n u*(2*k+ell n*g)+2*(a-b-ell n*j)
theorem even_gauge (n u k g a b j v alpha beta th : R) :
    M n u (k+ell n*v-2*alpha) (g-2*v)
       (a-2*th-2*u*alpha)
       (b+ell n*beta-2*((2*u-f u)*alpha+th))
       (j-alpha-beta)=M n u k g a b j := by
  simp only [M,D,ell,f]
  grind

/-- X=H-K-rK' after substituting the physical master. We store fX
and its logarithmic radial derivative, p=Ψ/r, v=dΨ/dr, s=rK'. -/
def Xnum (n u p k : R) := D n u*(n+1)*p-(D n u+f u)*k
def XnumSlope (n u p v k s : R) :=
  (n+1)*((-3*u)*p+D n u*(v-p))
  -((-3*u)+2*u)*k-(D n u+f u)*s
theorem scalar_constraint (n u p v k s : R) :
    2*(f u*XnumSlope n u p v k s-2*u*Xnum n u p k)
      +(ell n+2)*Xnum n u p k+2*ell n*f u*k+(ell n+2*u)*f u*s =
    ell n*(D n u*(f u*v-k)+cnum n u*p) := by
  simp only [XnumSlope,Xnum,D,ell,cnum,f]
  grind

/-- The residual second momentum equation is the same exact
coefficient which reconstructed the angular metric from δR=0. -/
theorem momentum_coefficient (n u : R) :
    2*(f u+D n u)-2*u=ell n ∧
    cnum n u=n*(n+1)+3*n*u+6*u^2 := by
  simp only [f,D,ell,cnum]
  constructor <;> grind

/-- Two integrations by parts in the polar ADM one-form give the same
n(n+1)/(2κ) canonical weight as in the axial parity channel. -/
theorem polar_symplectic (n u : R) :
    2*f u-2*u+2*D n u-(n+1)=n+1 ∧
    D n u*(-f u+2*u+2*(n+1)-2*D n u)-3*u*f u=n*f u := by
  simp only [f,D]
  constructor <;> grind

#print axioms even_gauge
#print axioms scalar_constraint
#print axioms momentum_coefficient
#print axioms polar_symplectic
end LQG.Kinematics.SchwarzschildPolarGeometry
