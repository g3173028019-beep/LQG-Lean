import LQG.Geometry.ALMDustTetraEdgeRateTomography

/-! One-clock rare events of the true bounded old-wedge graph projections.
The spatial probability limit and self-adjoint evolution are analytic
in alm-dust-loop-rate-metric-and-spatial-poisson.md. -/
namespace LQG.Geometry.ALMDustRareLoopField
open LQG.Geometry.QSDMilneBulkHeatSpectrum
open LQG.Geometry.ALMDustTetraEdgeRateTomography
open Lean.Grind

def O : Vec Int := ⟨0,0,0⟩
def A : Vec Int := ⟨1,0,0⟩
def B : Vec Int := ⟨1,1,0⟩
def C : Vec Int := ⟨1,1,1⟩

def sq (x y : Vec Int) : Int := dot (minus x y) (minus x y)

theorem actualKuhnEdges :
    [sq O A,sq O B,sq O C,sq A B,sq A C,sq B C] = [1,2,3,1,2,1] ∧
    det A B C=1 := by decide

/-- A cube has six ordered Kuhn cells; one, two and three edge-square
classes have masses proportional to 18,24,18 respectively. -/
theorem markedIntensities (γ : Rat) :
    6*(3*(1*γ))=18*γ ∧ 6*(2*(2*γ))=24*γ ∧
    6*(1*(3*γ))=18*γ ∧
    6*((3*1+2*2+1*3)*γ)=60*γ := by
  repeat' constructor <;> grind

/-- A single-site Laplace factor for exclusive genuine loop marks.
Joint-site independence is not assumed by this algebraic identity. -/
theorem oneSiteMarks (q₁ q₂ q₃ e₁ e₂ e₃ : Rat) :
    (1-(q₁+q₂+q₃))+q₁*e₁+q₂*e₂+q₃*e₃ =
      1-(q₁*(1-e₁)+q₂*(1-e₂)+q₃*(1-e₃)) := by grind

theorem scaledTwoLoopLoss {R : Type} [CommRing R] (h s : R) :
    (s^2*h^3)^2=s^4*h^6 ∧ (s^2*h^3)*h^3=s^2*h^6 := by
  constructor <;> grind

/-- At a fixed clock the variance of exclusive count with success
probability p is p-p². An array of small independent sites therefore
loses only sum p² from its limiting Poisson variance. -/
theorem bernoulliVariance (p : Rat) :
    p*(1-p)^2+(1-p)*p^2 = p-p^2 := by grind

end LQG.Geometry.ALMDustRareLoopField
