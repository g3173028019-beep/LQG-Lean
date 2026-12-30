import Lean

namespace LQG.SpinFoam.TriangleBoundaryKernel
open Lean.Grind
variable {K : Type} [CommRing K]
structure M (K : Type) where
  a : K
  b : K
  c : K
  d : K

def det (p : M K) := p.a*p.d-p.b*p.c
def act (p : M K) (x y : K) := (p.a*x+p.b*y, p.c*x+p.d*y)
/-- (det B) B diag(u,v) B⁻¹. Its two columns are the actual Hopf-ray spinors. -/
def torus (z : M K) (u v : K) : M K :=
  ⟨u*z.a*z.d-v*z.b*z.c, (v-u)*z.a*z.b, (u-v)*z.c*z.d, v*z.d*z.a-u*z.c*z.b⟩
theorem stabilizes_pair (z : M K) (u v : K) :
    act (torus z u v) z.a z.c=(u*det z*z.a,u*det z*z.c) ∧
    act (torus z u v) z.b z.d=(v*det z*z.b,v*det z*z.d) := by
  constructor <;> apply Prod.ext <;> simp only [act,torus,det] <;> grind only
theorem subgroup_det (z : M K) (u v : K) : det (torus z u v)=(u*v)*(det z)^2 := by
  simp only [torus,det]; grind only

def gammaMap (g x y : K) := (g*x+y,x-g*y)
theorem tangent_jacobian (g : K) : det (⟨g,1,1,-g⟩ : M K)= -(1+g^2) := by
  simp only [det]; grind only
theorem tangent_pair_phase (g x y b c : K) :
    (gammaMap g x y).1*b+(gammaMap g x y).2*c=(x*c+y*b)+g*(x*b-y*c) := by
  simp only [gammaMap]; grind only
theorem tangent_involution (g x y : K) :
    gammaMap g (gammaMap g x y).1 (gammaMap g x y).2=((1+g^2)*x,(1+g^2)*y) := by
  apply Prod.ext <;> simp only [gammaMap] <;> grind only
#print axioms stabilizes_pair
#print axioms subgroup_det
#print axioms tangent_jacobian
end LQG.SpinFoam.TriangleBoundaryKernel
