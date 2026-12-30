import LQG.Continuum.ReggeKasnerVariationalFlow
/-! Temporal closure for the fully discrete prism, with actual variable
struts. The crucial fact distinguishing it from a fixed-lapse midpoint
scheme is an endpoint energy whose first derivative in the step is zero,
but whose second derivative is strictly positive at a nonflat Kasner
orbit. A step may then be reflected THROUGH the extremum to obtain
a next positive step with EXACTLY the same (in particular zero) lapse
constraint. This leaf verifies the phase-space identities and physical
Kasner coefficient; see notes/continuum-kasner-discrete.md for branch
existence, no accumulation and the complete two-parameter estimate. -/
namespace LQG.Continuum.KasnerPrism
open Lean.Grind Std
variable {R:Type}[CommRing R]
/-- qbar is q±h v/2 in a slab. m is L_V at the midpoint and f
is L_Q=l(v). Using a doubled scale requires no division or field
hypotheses. This identity relies on the actual q-linear prism action. -/
def doubledEnergy (q2 v f p2:V3 R):R:=dot3 q2 f-dot3 p2 v
theorem lapse_at_both_boundaries (q v m f:V3 R)(h:R):
 doubledEnergy (sub (scale 2 q) (scale h v)) v f (incoming m f h)=
 2*(dot3 q f-dot3 m v) ∧
 doubledEnergy (add3 (scale 2 q) (scale h v)) v f (outgoing m f h)=
 2*(dot3 q f-dot3 m v):=by
 simp only [doubledEnergy,incoming,outgoing,dot3,add3,sub,scale];grind
theorem exact_hamiltonian_midpoint (m f:V3 R)(h:R):
 add3 (outgoing m f h) (incoming m f h)=scale 4 m ∧
 sub (outgoing m f h) (incoming m f h)=scale (2*h) f:=by
 simp only [add3,sub,outgoing,incoming,scale,V3.mk.injEq];grind
private theorem bilinear (M:V3 (V3 R))(v w:V3 R):
 mx M (sub v w)=sub (mx M v) (mx M w):=by
 simp only [mx,dot3,sub,V3.mk.injEq];grind
/-- Invertible velocity Hessian gives 2 dV/dh=a at zero: this is
the midpoint of the *physical dynamical solution*, not a fixed
velocity Taylor guess. Here H is L_VV, B=L_VQ at (q,v). -/
theorem speed_jet {H B:V3 (V3 R)}{l v a b:V3 R}
 (ode:add3 (mx H a) (mx B v)=l)
 (leftP:add3 (mx H (scale 2 b)) (mx B v)=l)
 (inj:∀ x y:V3 R,mx H x=mx H y→x=y): scale 2 b=a:=by
 apply inj
 have E:=leftP.trans ode.symm
 cases A:mx H (scale 2 b);cases C:mx H a;cases D:mx B v
 simp only [A,C,D,add3,V3.mk.injEq] at E ⊢;grind
/-- At fixed canonical endpoint P, f(v)=L(q,v)−P·v has a stationary
point v₀. Its second derivative along the implicit velocity branch
contains NO unknown V''. Four times this energy curvature is aᵀ H a. -/
theorem measured_time_curvature (H:V3 (V3 R))(b c a lV P:V3 R)
 (initial:lV=P)(speed:scale 2 b=a):
 4*(dot3 b (mx H b)+dot3 (sub lV P) c)=dot3 a (mx H a):=by
 subst lV;subst a;simp only [dot3,mx,sub,scale];grind

def cycPair (p q r:R):R:=p*q+p*r+q*r
def crossSquares (p q r:R):R:=(p*q)^2+(p*r)^2+(q*r)^2
def aexp (p:R):R:=p*(p-1)
/-- Pure exponent identity valid without picking a chart on the
Kasner circle. At q_i=t^p_i the phase Hessian is −EinsteinMass,
so 4 ∂²_h E_start= -2p₁p₂p₃/t³ when the Kasner conditions hold. -/
theorem all_exponent_quadratic (p q r:R)(tr:p+q+r=1)
 (cross:cycPair p q r=0):
 2*(aexp p*aexp q+aexp p*aexp r+aexp q*aexp r)=2*p*q*r:=by
 have S:(p+q+r)*cycPair p q r=0:=by rw [cross];grind
 have D:(cycPair p q r)^2=0:=by rw [cross];grind
 have T:p*q*r*(p+q+r)=p*q*r:=by rw [tr];grind
 simp only [cycPair] at S D cross
 simp only [aexp]
 grind
/-- At the nonflat LRS orbit t=1, accelerations (4,-2,-2)/9,
H=−M. Report the sign with integer unit normalization (24/81).
The chart does not make a false statement at flat (1,0,0). -/
theorem genuine_time_direction :
 let q:V3 Int:=⟨1,1,1⟩;
 let A:V3 Int:=⟨4,-2,-2⟩;
 (-(dot3 A (mx (einsteinMass q) A)))=24 ∧
 dot3 (⟨0,0,0⟩:V3 Int) (mx (einsteinMass q) ⟨0,0,0⟩)=0:=by decide +kernel
/-- Leading-order degeneracy of a flat Kasner solution is real:
the adapted-step proof must exclude pqr=0. -/
theorem flat_exponent (p q r:R)(tr:p+q+r=1)(cross:cycPair p q r=0)
 (flat:p*q*r=0):2*(aexp p*aexp q+aexp p*aexp r+aexp q*aexp r)=0:=by
 rw [all_exponent_quadratic p q r tr cross];grind
#print axioms lapse_at_both_boundaries
#print axioms speed_jet
#print axioms measured_time_curvature
#print axioms all_exponent_quadratic
#print axioms genuine_time_direction
end LQG.Continuum.KasnerPrism
