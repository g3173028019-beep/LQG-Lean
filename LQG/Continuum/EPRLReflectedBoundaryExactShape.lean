import LQG.Continuum.EPRLReflectedBoundaryVolumeSector
import LQG.Continuum.EPRLTreeDiskShapeRefinement

/-! Exact intrinsic angular state of the original genuine
nonzero-exterior figure-eight volume transition. Local
path reversal antisymmetrizes both actual spin-half loop
pairs, hence the physical odd state is the product singlet. -/
namespace LQG.Continuum.EPRLReflectedBoundaryExactShape
open LQG.Continuum.EPRLTreeDiskShapeRefinement
abbrev Q := Rat

def transpose (x:M2) : M2 := ⟨x.a,x.c,x.b,x.d⟩
def eps : M2 := ⟨0,1,-1,0⟩
def epsInv : M2 := ⟨0,-1,1,0⟩

/-- Algebraic epsilon identity underlying the actual
dual-adjoint path reversal (complex adjoint in the full
Lorentz proof). -/
theorem openLoopTranspose (l:M2) :
 transpose (mul l eps)=scale (-1) (mul (mul (mul eps (transpose l)) epsInv) eps) :=
 by cases l; simp [transpose,mul,eps,epsInv,scale]; grind

/-- An antisymmetric two-spin-half tensor is a scalar
multiple of the unique physical normalized singlet. -/
theorem antisymmetrizedPairIsSinglet (a b c d:Q)
 (ha:a = -a) (hd:d = -d) (hc:c = -b) :
 (M2.mk a b c d)=scale b eps := by
 simp [scale,eps]
 grind

/-- Product-singlet basis vector A is the exact physical
odd cut state under the native figure-eight contraction.
P12 belongs to one triangular loop; P23/P13 are cross
loop recouplings. -/
def productSingletExpectation (x:M2) : Q := x.a

theorem exactLoopCosine :
 productSingletExpectation (angle s12) = -1 := by decide +kernel

theorem exactCrossLoopCosine :
 productSingletExpectation (angle s23)=0 ∧
 productSingletExpectation (angle s13)=0 := by decide +kernel

def singletVariance (x:M2) : Q :=
 productSingletExpectation (mul x x)-productSingletExpectation x^2

theorem loopAngleSharp :
 singletVariance (angle s12)=0 := by decide +kernel

theorem crossLoopAngleVariance :
 singletVariance (angle s23)=1/3 ∧
 singletVariance (angle s13)=1/3 := by decide +kernel

theorem crossLoopSingletProbability :
 (1-productSingletExpectation s23)/2=1/4 ∧
 (1-productSingletExpectation s13)/2=1/4 := by decide +kernel

end LQG.Continuum.EPRLReflectedBoundaryExactShape
