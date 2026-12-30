import LQG.Continuum.ReggeConformalStarJacobian
/-! Multiplicative body coordinate s_D=h² y_A² y_D²(3+η)
commutes with all conformal variations. Exact flat-cell inverse-Gram
and finite-electrical response identities used for mixed static elimination. -/
namespace LQG.Continuum.ReggeStaticCondensation
open ReggeConformalStar

def diagonal : E := ⟨0,3,1,2⟩
/-- Every marked variation vanishes even inside each individual tetra
before the incidence sum: necessary for a uniformly small reduced action. -/
theorem first_conformal_response_zero : ∀m : Fin 4,
 edgeAngle diagonal m.val=0 := by decide +kernel

/-- Covariant g has g_ac=s and unit diagonal. Multiply g^{-1} by
det(g)=1−s² before evaluating its genuine face normals. -/
def adj (s : Rat) (x y : Q3) : Rat :=
 x.x*y.x+(1-s*s)*x.y*y.y+x.z*y.z-s*(x.x*y.z+x.z*y.x)

theorem true_inverse (s : Rat) (x y : Q3) :
 adj s ⟨x.x+s*x.z,x.y,x.z+s*x.x⟩ y =
 (1-s*s)*dot x y := by simp [adj,dot]; grind

theorem exact_dihedral (s : Rat) :
 adj s (normal 1) (normal 1)=2-s*s ∧
 adj s (normal 2) (normal 2)=2-s*s ∧
 -(adj s (normal 1) (normal 2))=1-s-s*s := by
 simp [adj,normal]; grind

/-- After multiplying by 9 the exact anisotropic reduced-action
quartic is N exp(f) U², U=E_x E_y+E_x E_z+E_y E_z. The unit
normalization below factors out N exp(f), with scaled body shape
mode z and quadratic −z²/4−Uz/3. -/
theorem complete_square (U z : Rat) :
 -(z*z)/4-U*z/3=U*U/9-(z+2*U/3)^2/4 := by grind
theorem maximizer (U : Rat) :
 -( (-2*U/3)*(-2*U/3))/4-U*(-2*U/3)/3=U*U/9 := by grind

/-- Standard uniform angular moments on S² yield 1/5 for
(n_x n_y+n_x n_z+n_y n_z)²; cross terms are reflection odd. -/
theorem shell_factor : (3*(1/15)/9 : Rat)=1/45 := by decide +kernel

#print axioms first_conformal_response_zero
#print axioms true_inverse
#print axioms exact_dihedral
#print axioms maximizer
end LQG.Continuum.ReggeStaticCondensation
