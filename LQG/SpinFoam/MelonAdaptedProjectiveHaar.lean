import LQG.SpinFoam.MelonRelativeFrameAlgebra

/-! Cancellation of the TRUE two CP¹ fiber Jacobians in eigenframe
coordinates. A cutoff in frames is permitted: when the spinor chart
depends on the spectator frames, the total map is block triangular.
The coefficient computed here is the remaining exact fiber density at
each frame, not one inserted by hand. -/
namespace LQG.SpinFoam.ClosedTransport.ProjectiveHaar
open Lean.Grind
variable {K R:Type} [Field K] [Field R]

def lift (E:Mat K) (u:K) : Vec K := (E.a+E.b*u,E.c+E.d*u)
def direction (E:Mat K) (u:K) : K := (lift E u).2/(lift E u).1
def jac (E:Mat K) (u:K) : K := det E/(lift E u).1^2

theorem projective_exact_secant (E:Mat K) (u v:K)
    (hu:(lift E u).1≠0) (hv:(lift E v).1≠0) :
    direction E v-direction E u =
      det E*(v-u)/((lift E v).1*(lift E u).1) := by
  let l:=lift E u;let h:=lift E v
  have delta:h.2*l.1-l.2*h.1=det E*(v-u) := by simp only [l,h,lift,det];grind
  change h.2/h.1-l.2/l.1=_/(h.1*l.1)
  rw [←delta]
  change l.1≠0 at hu
  change h.1≠0 at hv
  grind

theorem normalized_lift (E:Mat K) (u:K) (hu:(lift E u).1≠0) :
    (1,direction E u)=smul ((lift E u).1)⁻¹ (lift E u) := by
  apply Prod.ext <;> simp only [direction,smul] <;> grind

/-- N is squared complex magnitude, S is a Hermitian spinor norm
squared. No normalization or equality of the two end frames appears. -/
structure HermitianSize (K R:Type) [Field K] [Field R] where
  N:K→R
  S:Vec K→R
  n1:N 1=1
  mul:∀a b,N (a*b)=N a*N b
  scale:∀a z,S (smul a z)=N a*S z

theorem norm_inv_of_nonzero (H:HermitianSize K R) (z:K) (hn:z≠0) :
    H.N z≠0 ∧ H.N z⁻¹=(H.N z)⁻¹ := by
  have J:=congrArg H.N (Field.mul_inv_cancel hn)
  rw [H.mul,H.n1] at J
  have h:H.N z≠0 := by intro e;rw [e] at J;exact Field.zero_ne_one (α:=R) (by grind)
  exact ⟨h,Field.eq_inv_of_mul_eq_one (by grind)⟩

theorem jac_numeric (H:HermitianSize K R) (E:Mat K) (u:K) (hu:(lift E u).1≠0) :
    H.N (jac E u)=H.N (det E)/(H.N (lift E u).1)^2 := by
  let d:=(lift E u).1
  change d≠0 at hu
  have dn:d^2≠0 := fun h=>hu (Field.of_pow_eq_zero d 2 h)
  have I:=(norm_inv_of_nonzero H (d^2) dn).2
  have sq:H.N (d^2)=(H.N d)^2 := by rw [show d^2=d*d from by grind,H.mul];grind
  change H.N (det E/d^2)=H.N (det E)/(H.N d)^2
  rw [Field.div_eq_mul_inv,H.mul,I,sq,Field.div_eq_mul_inv]

def bareDensity (H:HermitianSize K R) (A B:Mat K) (z:Vec K) : R :=
  (H.S (applyMat A z)*H.S (applyMat B z))⁻¹

theorem fiber_mass_cancel (H:HermitianSize K R) (A B E:Mat K) (u:K) (hu:(lift E u).1≠0) :
    H.N (jac E u)*bareDensity H A B (1,direction E u) =
      H.N (det E)*bareDensity H A B (lift E u) := by
  let d:=(lift E u).1
  obtain ⟨n0,ni⟩:=norm_inv_of_nonzero H d hu
  rw [jac_numeric H E u hu,normalized_lift E u hu]
  unfold bareDensity
  rw [transport_linear_scale,transport_linear_scale,H.scale,H.scale]
  change H.N (det E)/(H.N d)^2*(H.N d⁻¹*_*(H.N d⁻¹*_))⁻¹=_
  rw [ni]
  simp only [Field.inv_mul,Field.inv_inv,Field.div_eq_mul_inv,Field.inv_pow]
  have I:=Field.mul_inv_cancel n0
  grind only

/-- The two matched fiber bases differ by the actual determinant-one
endpoint transport. Their determinants agree, whatever its boost:
the full two-ray mass carries squared norm of det E TWICE. -/
theorem physical_pair_fiber_mass (H:HermitianSize K R) (A B U V E T:Mat K) (u v:K)
    (dT:det T=1) (hu:(lift E u).1≠0) (hv:(lift (matMul T E) v).1≠0) :
    let E':=matMul T E
    (H.N (jac E u)*bareDensity H A B (1,direction E u))*
      (H.N (jac E' v)*bareDensity H U V (1,direction E' v))=
      (H.N (det E))^2*(bareDensity H A B (lift E u)*bareDensity H U V (lift E' v)) := by
  dsimp only
  rw [fiber_mass_cancel H A B E u hu,fiber_mass_cancel H U V (matMul T E) v hv,
    determinant_product,dT,Semiring.one_mul]
  grind only

#print axioms projective_exact_secant
#print axioms fiber_mass_cancel
#print axioms physical_pair_fiber_mass
end LQG.SpinFoam.ClosedTransport.ProjectiveHaar
