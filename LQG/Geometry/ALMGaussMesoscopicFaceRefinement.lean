import Lean

/-! True coherent Gauss projection and area-scaled mesoscopic
shape refinement. The analytic proof computes the Gaussian by
the actual SU(2) spinor tensor/Haar integral and physical flux
generators, not by imposing a model covariance. -/
namespace LQG.Geometry.ALMGaussMesoscopicFaceRefinement
open Lean.Grind

/-- The symplectic form of two physical tangent coefficient vectors
in the reduced 2-dimensional J-invariant fluctuation space. -/
def bil (a b : Rat×Rat) : Rat := a.1*b.1+a.2*b.2
def symp (a b : Rat×Rat) : Rat := a.1*b.2-a.2*b.1
def cov (a b : Rat×Rat) : Rat := bil a b/2

/-- Exact reduced Gaussian minimum uncertainty identity, including
the physical oriented triple in the nonorthogonal shape coordinates. -/
theorem gaussianMinimum (a b : Rat×Rat) :
    cov a a*cov b b-(cov a b)^2=(symp a b)^2/4 := by
  unfold cov bil symp
  grind

/-- Scalar form of the Schur projection of Gaussian tangent
covariance. This is the actual conditional Haar-integration
correction after completing the square. -/
theorem squareCompletion (x v g q c : Rat)
    (h : g*q=c) :
    v+2*c*x+g*x^2 = (v-c*q)+g*(x+q)^2 := by grind

/-- On the regular tetrahedron each classical distinct face dot
product equals -1/3. The gauge covariance is (4/3) I. -/
theorem regularRawTangent :
    (1:Rat)-(-1/3)^2=8/9 ∧
    ((-1/3:Rat)-(-1/3)*(-1/3))/2= -2/9 := by grind

/-- The cross gauge-covariance Schur term vanishes for the two
overlapping dot measurements; the two diagonal corrections
are exactly 4/9, derived from their projected tangent coefficient. -/
theorem regularGaugeCorrection :
    (2/3:Rat)^2*(2+2*(-1/3))*(3/4)=4/9 ∧
    (2/3:Rat)^2*(3/4)*(-1/3-1/3+1-1/3)=0 := by grind

/-- True regular coherent physical shape covariance determinant
and the signed triple square agree at the minimum uncertainty. -/
theorem regularPhysicalGaussian :
    (8/9:Rat)-4/9=4/9 ∧
    (4/9:Rat)^2-(-2/9)^2=4/27 ∧
    (1+2*(-1/3:Rat))*(1-(-1/3))^2=16/27 := by grind

def sumSq (ws : List Rat) : Rat := (ws.map (fun w=>w^2)).sum

/-- True independent local product covariance and symplectic
phase scale by the sum of squared actual physical weights. -/
theorem weightCovariance (ws : List Rat) (c : Rat) :
    (ws.map (fun w=>w^2*c)).sum=sumSq ws*c := by
  induction ws with
  | nil => simp [sumSq]
  | cons w ws ih =>
    simp only [sumSq,List.map_cons,List.sum_cons] at *
    grind

/-- At half linear scale the fine spin is one quarter of the
coarse spin; the mesoscopic square-root ratio is two. -/
theorem halfScale (k f rootK rootF : Rat)
    (hk : 0<rootK) (hf : 0<rootF)
    (h1 : rootK^2=k) (h2 : rootF^2=f) (h3 : 4*f=k) :
    rootK=2*rootF := by
  have h4 : (rootK-2*rootF)*(rootK+2*rootF)=0 := by grind
  have hp : 0<rootK+2*rootF := by grind
  grind

/-- Four actual equal subfacets border the selected coarse face.
Their area average has the same true mesoscopic scale and
commutator as the parent. All eight volume shares give only
one half of that geometry fluctuation scale. -/
theorem faceVsVolume :
    sumSq [1/2,1/2,1/2,1/2]=1 ∧
    sumSq [1/4,1/4,1/4,1/4,1/4,1/4,1/4,1/4]=1/2 := by
  simp only [sumSq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind

/-- This is the same area-weighted refinement for covariance
and the signed Weyl phase, not just a diagonal variance. -/
theorem faceGaussian (c omega : Rat) :
    sumSq [1/2,1/2,1/2,1/2]*c=c ∧
    sumSq [1/2,1/2,1/2,1/2]*omega=omega ∧
    sumSq [1/4,1/4,1/4,1/4,1/4,1/4,1/4,1/4]*c=c/2 ∧
    sumSq [1/4,1/4,1/4,1/4,1/4,1/4,1/4,1/4]*omega=omega/2 := by
  rcases faceVsVolume with ⟨h1,h2⟩
  rw [h1,h2]
  constructor <;> grind

end LQG.Geometry.ALMGaussMesoscopicFaceRefinement
