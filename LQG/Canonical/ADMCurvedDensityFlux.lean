import LQG.Canonical.ADMCurvedContraction
/-! At arbitrary curved ADM data the off-shell H−H density agrees with
the shift-constraint density modulo an explicit ordinary divergence.
We compute the covariant Hessian and the FULL covariant divergence of
the weight-one momentum from their coordinate formulas. A cancellation
uses torsionlessness; another uses symmetry of π, not isotropic π.
No conformal-metric ansatz, trace restriction or vanishing Christoffels. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
abbrev Vec (R:Type):=Ix→R
abbrev Gamma (R:Type):=Ix→Ix→Ix→R
structure Derivs (R:Type) [CommRing R] where
  d:Ix→R→R
  add:∀i a b,d i (a+b)=d i a+d i b
  sub:∀i a b,d i (a-b)=d i a-d i b
  mul:∀i a b,d i (a*b)=d i a*b+a*d i b

theorem three_add (f g:Ix→R):three (fun i=>f i+g i)=three f+three g:=by unfold three;grind
theorem three_sub (f g:Ix→R):three (fun i=>f i-g i)=three f-three g:=by unfold three;grind
theorem three_left (a:R)(f:Ix→R):three (fun i=>a*f i)=a*three f:=by unfold three;grind
theorem three_right (a:R)(f:Ix→R):three (fun i=>f i*a)=three f*a:=by unfold three;grind
theorem three_swap (f:Ix→Ix→R):three (fun i=>three (fun j=>f i j))=three (fun j=>three (fun i=>f i j)):=by unfold three;grind
theorem three_d (D:Derivs R)(i:Ix)(f:Ix→R):D.d i (three f)=three (fun j=>D.d i (f j)):=by simp only [three,D.add]
def pair (P H:Mat R):R:=three fun i=>three fun j=>P i j*H i j
theorem trace_to_pair (P H:Mat R)(sym:∀i j,P i j=P j i):tr (prod P H)=pair P H:=by
  change three (fun i=>three (fun j=>P i j*H j i))=_
  rw [three_swap];congr 1;funext i;congr 1;funext j;rw [sym]
def beta (D:Derivs R)(N M:R)(i:Ix):R:=N*D.d i M-M*D.d i N
def hess (D:Derivs R)(Γ:Gamma R)(u:R)(i j:Ix):R:=
  D.d i (D.d j u)-three (fun k=>Γ k i j*D.d k u)
/-- Both Christoffel index terms and the weight-one trace term occur
before the simplification. Γ k i j is Γ^k_ij. -/
def divMomentum (D:Derivs R)(Γ:Gamma R)(P:Mat R)(j:Ix):R:=
  three fun i=>D.d i (P i j)+three (fun k=>
    Γ i i k*P k j+Γ j i k*P i k-Γ k i k*P i j)
def reducedDiv (D:Derivs R)(Γ:Gamma R)(P:Mat R)(j:Ix):R:=
  three fun i=>D.d i (P i j)+three (fun k=>Γ j i k*P i k)
theorem momentum_density (D:Derivs R)(Γ:Gamma R)(torsion:∀k i j,Γ k i j=Γ k j i)
    (P:Mat R)(j:Ix):divMomentum D Γ P j=reducedDiv D Γ P j:=by
  have e:three (fun i=>three (fun k=>Γ i i k*P k j))=
      three (fun i=>three (fun k=>Γ k i k*P i j)):=by
    rw [three_swap];congr 1;funext i;congr 1;funext k;rw [torsion k k i]
  simp only [divMomentum,reducedDiv,three_sub,three_add]
  grind

def flux (P:Mat R)(v:Vec R)(i:Ix):R:=three (fun j=>P i j*v j)
def ordinaryDiv (D:Derivs R)(v:Vec R):R:=three (fun i=>D.d i (v i))
theorem symmetric_cross (P:Mat R)(sym:∀i j,P i j=P j i)(a b:Vec R):
    three (fun i=>three (fun j=>P i j*(a i*b j)))=
    three (fun i=>three (fun j=>P i j*(b i*a j))) := by
  rw [three_swap];congr 1;funext i;congr 1;funext j;rw [sym j i];grind

theorem beta_identity (D:Derivs R)(Γ:Gamma R)(N M:R)(i j:Ix):
    N*hess D Γ M i j-M*hess D Γ N i j=
      D.d i (beta D N M j)-(D.d i N*D.d j M-D.d i M*D.d j N)-
        three (fun k=>Γ k i j*beta D N M k):=by
  simp only [hess,beta,D.sub,D.mul,three];grind

private theorem contract_hess (D:Derivs R)(Γ:Gamma R)(P:Mat R)(N M:R):
    N*pair P (hess D Γ M)-M*pair P (hess D Γ N)=
      three (fun i=>three (fun j=>P i j*(N*hess D Γ M i j-M*hess D Γ N i j))) := by
  unfold pair
  have e(i j):P i j*(N*hess D Γ M i j-M*hess D Γ N i j)=
      N*(P i j*hess D Γ M i j)-M*(P i j*hess D Γ N i j):=by grind
  simp only [e,three_sub,three_left]

/-- Antisymmetrization removes all ultralocal curvature/kinetic terms.
The remaining ordinary divergence disappears after smearing on a closed
slice or against data with the required support. The integral version
requires that analytic boundary argument separately. -/
theorem green_density (D:Derivs R)(Γ:Gamma R)(torsion:∀k i j,Γ k i j=Γ k j i)
    (P:Mat R)(sym:∀i j,P i j=P j i)(N M:R):
    N*pair P (hess D Γ M)-M*pair P (hess D Γ N)=
      ordinaryDiv D (flux P (beta D N M))-three (fun j=>beta D N M j*divMomentum D Γ P j):=by
  let v:=beta D N M
  have cross:=symmetric_cross P sym (fun i=>D.d i N) (fun i=>D.d i M)
  have cov:three (fun i=>three (fun j=>P i j*three (fun k=>Γ k i j*v k)))=
      three (fun k=>v k*three (fun i=>three (fun j=>Γ k i j*P i j))):=by
    unfold three;grind
  have dd:three (fun i=>three (fun j=>D.d i (P i j)*v j))=
      three (fun j=>v j*three (fun i=>D.d i (P i j))):=by
    rw [three_swap];simp only [three_right];unfold three;grind
  have b(i j):P i j*(N*hess D Γ M i j-M*hess D Γ N i j)=
      P i j*D.d i (v j)-(P i j*(D.d i N*D.d j M)-P i j*(D.d i M*D.d j N))-
        P i j*three (fun k=>Γ k i j*v k):=by rw [beta_identity];grind
  rw [contract_hess]
  change _=ordinaryDiv D (flux P v)-three (fun j=>v j*divMomentum D Γ P j)
  simp only [b,three_sub,cross,cov,ordinaryDiv,flux,three_d,D.mul,three_add,
    dd,momentum_density D Γ torsion,reducedDiv,Semiring.left_distrib]
  grind
#print axioms momentum_density
#print axioms green_density
end LQG.Canonical.CurvedADM
