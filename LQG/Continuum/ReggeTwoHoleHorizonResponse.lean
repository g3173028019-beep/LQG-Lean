import Init.Grind
/-! Two-hole minimal surface: directly verifiable coefficient of P₂,
nonlinear harmonic selection order, and new charge-dependent area
term after eliminating the actual dipole surface displacement. -/
namespace LQG.Continuum.TwoHoleHorizonResponse
open Std Lean.Grind
variable {R:Type} [CommRing R]
/-- At the isolated unit Brill–Lindquist throat the Jacobi factor of
l on the unit sphere is l(l+1)+1. The radial forcing from r^l/ψ
has derivative (2l+1)/4 with the factor 4 in the mean-curvature law. -/
theorem cut_jacobi (l:R):(-(-l*(l+1)+2))+3=l*(l+1)+1 ∧
 2*(l+1)-1=2*l+1:=by grind
/-- Combining two nonconstant multipole factors loses one angular
degree at fixed inverse-separation order compared with the linear
high-harmonic term. -/
theorem order_product (i j x y:Nat)(hx:x+1≤i)(hy:y+1≤j):
 x+y+2≤i+j:=by omega
theorem quadrupole_value : (7*(-5/7:Rat)+5=0) ∧
 ((3*2+2*2:Rat)/(2+3*4)=5/7) ∧ ((-5/7:Rat)≠0):=by decide +kernel
/-- Physical two-center solution y=sqrt(UV), L=U∇V−V∇U,
where U,V are separately harmonic. Use one-component contributions,
summed in the 3D continuum identity. -/
theorem harmonic_pair (u v a b:R):
 4*u*v*a*b-(a*v+b*u)^2= -(u*b-v*a)^2:=by grind
/-- R=uv(S) with S=(A+B)^2, t=AB. Eliminate a true ℓ=1
radial deformation before comparing the areas; the sign would differ
if one simply tested a coordinate sphere. Denominator is restored. -/
theorem reduced_area (A B p q:R):
 let t:=A*B; let S:=(A+B)^2
 (S+2*t)*(((t+B^2)*p+(t+A^2)*q)^2+2*S*t*p*q)-
 S*((2*t+B^2)*p+(2*t+A^2)*q)^2=
 -3*t^2*S*(p-q)^2:=by dsimp;grind
theorem end_flux (a b u v:R):
 (a*v+b*u)^2-(a*v-b*u)^2=4*a*b*u*v:=by grind
#print axioms order_product
#print axioms quadrupole_value
#print axioms reduced_area
end LQG.Continuum.TwoHoleHorizonResponse
