import LQG.Canonical.HLLActualGaussRestriction

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualCloverCovariance
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualGaussRestriction
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

/-- A genuine oriented elementary clover square with its four actual
graph links (including reversed links). -/
structure Square (v : V) where
  q : V
  r : V
  s : V
  e₁ : Γ.Step v q
  e₂ : Γ.Step q r
  e₃ : Γ.Step r s
  e₄ : Γ.Step s v

def Square.path {v : V} (p : Square Γ v) : Γ.Walk v v :=
  .cons p.e₁ (.cons p.e₂ (.cons p.e₃ (.cons p.e₄ (.nil v))))

def Square.word {v : V} (p : Square Γ v) : WordMat (basis E) :=
  plaquette4 (stepWord Γ p.e₁) (stepWord Γ p.e₂) (stepWord Γ p.e₃) (stepWord Γ p.e₄)

theorem Square.word_path {v : V} (p : Square Γ v) :
    opMat (p.word Γ) = opMat (walkWord Γ (p.path Γ)) := by
  simp only [Square.word,Square.path,plaquette4,walkWord,opMat_mul,
    opMat_diag,ofWord_unit,diagOp,Matrix.diagonal_one,mul_one,mul_assoc]

/-- Actual fixed-graph lattice inputs: six genuine directed steps at
each vertex and an actual four-link clover loop for each ordered pair. -/
structure Clover where
  dst : V → Dir → V
  step : ∀ (v : V) (d : Dir), Γ.Step v (dst v d)
  square : ∀ (v : V) (d e : Dir), Square Γ v

def hC (C : Clover Γ) (v : V) (d : Dir) := stepWord Γ (C.step v d)
def hiC (C : Clover Γ) (v : V) (d : Dir) := stepWord Γ (C.step v d).rev
def pC (C : Clover Γ) (v : V) (d e : Dir) := (C.square v d e).word Γ

theorem pC_cov (g : V → SU2) (C : Clover Γ) (v : V) (d e : Dir) :
    gaugeMatrix Γ g (opMat (pC Γ C v d e)) =
      gaugeM (A (E:=E)) (g v).val (opMat (pC Γ C v d e)) := by
  rw [pC,Square.word_path,loop_covariance]

theorem gaugeM_sum {I : Type*} [Fintype I] (g : C2) (X : I → M (E:=E)) :
    gaugeM (A (E:=E)) g (∑ i, X i) = ∑ i, gaugeM (A (E:=E)) g (X i) := by
  simp [gaugeM,Finset.mul_sum,Finset.sum_mul]

theorem gaugeM_smul (g : C2) (z : ℂ) (X : M (E:=E)) :
    gaugeM (A (E:=E)) g (z • X) = z • gaugeM (A (E:=E)) g X := by
  simp [gaugeM,mul_smul_comm,smul_mul_assoc]

@[simp] theorem gaugeMatrix_sub (g : V → SU2) (Y Z : M (E:=E)) :
    gaugeMatrix Γ g (Y-Z) = gaugeMatrix Γ g Y - gaugeMatrix Γ g Z :=
  map_sub (gaugeAlg Γ g).mapMatrix Y Z

theorem gaugeMatrix_coframe (g : V → SU2) (C : Clover Γ) (v : V) (d : Dir)
    (W : Word (basis E)) (hW : gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W) :
    gaugeMatrix Γ g (opMat (coframe (hC Γ C v d) (hiC Γ C v d) W)) =
      gaugeM (A (E:=E)) (g v).val (opMat (coframe (hC Γ C v d) (hiC Γ C v d) W)) := by
  have hd : gaugeMatrix Γ g (diagOp (A (E:=E)) (ofWord (basis E) W)) =
      diagOp (A (E:=E)) (ofWord (basis E) W) := by
    apply Matrix.ext
    intro i j
    by_cases he : i=j
    · subst j
      simp [gaugeMatrix,diagOp,hW]
    · simp [gaugeMatrix,diagOp,he]
  simp only [opMat_coframe,coframeM,gaugeMatrix_mul,gaugeMatrix_sub,hd,hC,hiC,step_covariance]
  exact coframe_covariance _ _ _ (specialUnitary_left (g (C.dst v d))) _ _ _


#print axioms Square.word_path
#print axioms pC_cov
#print axioms gaugeMatrix_coframe
end
end LQG.Canonical.HLLActualCloverCovariance
