import LQG.Canonical.TetradCartanVacuum
import LQG.Canonical.TriadGauss
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Boost/rotation components of actual so(3,1) endomorphisms, in signature
(−+++). The real Holst projector I−α⋆ acts on the internal bivector index,
not on the coordinate two-form. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def toSpace (u : V) : V3 := ![u 1,u 2,u 3]
def spatialLeg (v : V3) : V := ![0,v 0,v 1,v 2]
def block (X : Bivector) : TMat :=
  Matrix.of ![![0,X.1 0,X.1 1,X.1 2],![X.1 0,0,-X.2 2,X.2 1],
            ![X.1 1,X.2 2,0,-X.2 0],![X.1 2,-X.2 1,X.2 0,0]]
def endOf (X : Bivector) : End := (block X).mulVecLin.toContinuousLinearMap

def pack (L : End) : Bivector :=
  (toSpace (L (dir 0)),![(L (dir 2)) 3,(L (dir 3)) 1,(L (dir 1)) 2])

theorem basis_value (X : Bivector) (i j : Idx) : endOf X (dir j) i=block X i j := by
  change ((block X)*ᵥ Pi.single j (1:ℝ)) i=_
  simp

theorem pack_endOf (X : Bivector) : pack (endOf X)=X := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [pack,toSpace,basis_value,block]

theorem skew_endOf (X : Bivector) (u v : V) :
    eta (endOf X u) v+eta u (endOf X v)=0 := by
  change eta ((block X)*ᵥ u) v+eta u ((block X)*ᵥ v)=0
  simp [eta,Matrix.mulVec,dotProduct,Fin.sum_univ_four,block]; ring

theorem pack_add (L M : End) : pack (L+M)=pack L+pack M := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem pack_smul (r : ℝ) (L : End) : pack (r • L)=r • pack L := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

def twoLeg (u v : V) : Bivector :=
  (u 0 • toSpace v - v 0 • toSpace u,-(toSpace u ⨯₃ toSpace v))
def bivPair (S F : Bivector) : ℝ := -(S.1 ⬝ᵥ F.1) + S.2 ⬝ᵥ F.2

def coupled (α : ℝ) (u v : V) (F : Bivector) : ℝ :=
  -bivPair (twoLeg u v) (internalStar (holstMap α F))

theorem coupled_components (α : ℝ) (u v : V) (F : Bivector) :
    coupled α u v F =
    -((twoLeg u v).1 ⬝ᵥ F.2)+α*((twoLeg u v).1 ⬝ᵥ F.1)-
        (twoLeg u v).2 ⬝ᵥ F.1-α*((twoLeg u v).2 ⬝ᵥ F.2) := by
  change -(-((twoLeg u v).1 ⬝ᵥ -(F.2-α • F.1))+(twoLeg u v).2 ⬝ᵥ (F.1-α • -F.2))=_
  simp [dotProduct_neg,dotProduct_sub,dotProduct_smul]; ring

theorem coupled_linear (α s : ℝ) (u v : V) (F X : Bivector) :
    coupled α u v (F+s • X)=coupled α u v F+s*coupled α u v X := by
  have h₁ : (s • X).1=s • X.1:=rfl
  have h₂ : (s • X).2=s • X.2:=rfl
  simp only [coupled_components,Prod.fst_add,Prod.snd_add,h₁,h₂,dotProduct_add,
    dotProduct_smul,smul_eq_mul]; ring

theorem two_spatial (p q : V3) : twoLeg (spatialLeg p) (spatialLeg q)=(0,-(p ⨯₃ q)) := by
  have h (v : V3) : toSpace (spatialLeg v)=v := by funext i; fin_cases i <;> rfl
  change ((0:ℝ) • toSpace (spatialLeg q)-(0:ℝ) • toSpace (spatialLeg p),-(toSpace (spatialLeg p) ⨯₃ toSpace (spatialLeg q))) = _
  rw [h p,h q]; simp only [zero_smul,sub_zero]

theorem spatial_pair (α : ℝ) (p q : V3) (F : Bivector) :
    coupled α (spatialLeg p) (spatialLeg q) F=(p ⨯₃ q) ⬝ᵥ (F.1+α • F.2) := by
  rw [coupled_components,two_spatial]; simp only [zero_dotProduct,neg_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring

#print axioms skew_endOf
#print axioms spatial_pair
end
end LQG.Canonical.Cartan4
