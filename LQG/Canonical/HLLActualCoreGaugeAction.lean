import LQG.Canonical.HLLActualGaugeHolonomyCovariance

/-! Conjugation by the genuine finite-spin Haar gauge action and its
action on the original oriented HLL open words, exact closed paths
and all actual four-edge plaquettes. -/
namespace LQG.Canonical.HLLActualCoreGaugeAction
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualGaugeHolonomyCovariance
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq
abbrev A := ACore (basis E)
abbrev M := Matrix (Fin 2) (Fin 2) (A (E:=E))

def U (g : V → SU2) : A (E:=E) := ofIsometry (basis E) (gaugeCoreEquiv Γ g)

theorem U_star_mul (g : V → SU2) : star (U Γ g) * U Γ g = 1 := by
  rw [U,HLLFiniteCoreStarAlgebra.star_isometry]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (gaugeCoreEquiv Γ g).symm_apply_apply x

theorem U_mul_star (g : V → SU2) : U Γ g * star (U Γ g) = 1 := by
  rw [U,HLLFiniteCoreStarAlgebra.star_isometry]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (gaugeCoreEquiv Γ g).apply_symm_apply x

def gaugeAlg (g : V → SU2) : A (E:=E) →ₐ[ℂ] A (E:=E) where
  toFun X := U Γ g * X * star (U Γ g)
  map_one' := by rw [mul_one,U_mul_star]
  map_mul' X Y := by
    simp only [mul_assoc]
    rw [←mul_assoc (star (U Γ g)) (U Γ g),U_star_mul,one_mul]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add,add_mul]
  commutes' c := by
    rw [←(Algebra.commutes c (U Γ g)),mul_assoc,U_mul_star,mul_one]

@[simp] theorem gaugeAlg_star (g : V → SU2) (X : A (E:=E)) :
    gaugeAlg Γ g (star X) = star (gaugeAlg Γ g X) := by
  change U Γ g * star X * star (U Γ g) = star (U Γ g * X * star (U Γ g))
  simp [mul_assoc]

theorem gaugeAlg_apply (g : V → SU2) (X : A (E:=E)) (x : preCore (E:=E)) :
    (gaugeAlg Γ g X).val x = gaugeCore Γ g (X.val ((gaugeCoreEquiv Γ g).symm x)) := by
  change (U Γ g * X * star (U Γ g)).val x = _
  rw [U,HLLFiniteCoreStarAlgebra.star_isometry]
  rfl

def opMat (X : WordMat (basis E)) : M (E:=E) :=
  fun i j => ofWord (basis E) (X i j)

theorem opMat_mul (X Y : WordMat (basis E)) :
    opMat (matMul X Y) = opMat X * opMat Y := by
  apply Matrix.ext
  intro i j
  simp [opMat,matMul,Matrix.mul_apply]

theorem opMat_sub (X Y : WordMat (basis E)) :
    opMat (matSub X Y) = opMat X - opMat Y := by
  apply Matrix.ext
  intro i j
  exact ofWord_sub (basis E) _ _

theorem opMat_diag (X : Word (basis E)) :
    opMat (diagW X) = diagOp (A (E:=E)) (ofWord (basis E) X) := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp [opMat,diagW,diagOp]
  · simp [opMat,diagW,diagOp,h,HLLNativeFiniteWords.zero]

theorem opMat_trace (X : WordMat (basis E)) :
    ofWord (basis E) (traceW X) = Matrix.trace (opMat X) := by
  rw [traceW,ofWord_sum]
  rfl

theorem opMat_coframe (h hi : WordMat (basis E)) (X : Word (basis E)) :
    opMat (coframe h hi X) = coframeM (A (E:=E)) (opMat h) (opMat hi) (ofWord (basis E) X) := by
  simp only [coframe,opMat_mul,opMat_sub,opMat_diag,coframeM]

theorem opMat_tau (a : Fin 3) :
    opMat (tauMat (basis E) a) = lift (A (E:=E)) (fun i j => tau a i j) := by
  apply Matrix.ext
  intro i j
  simp only [opMat,tauMat,ofWord_scale,ofWord_unit,lift_apply]
  rw [Algebra.smul_def,mul_one]
  rfl

def gaugeMatrix (g : V → SU2) (X : M (E:=E)) : M (E:=E) :=
  (gaugeAlg Γ g).mapMatrix X

@[simp] theorem gaugeMatrix_star (g : V → SU2) (X : M (E:=E)) :
    gaugeMatrix Γ g (star X) = star (gaugeMatrix Γ g X) := by
  apply Matrix.ext
  intro i j
  exact gaugeAlg_star Γ g (X j i)

@[simp] theorem gaugeMatrix_mul (g : V → SU2) (X Y : M (E:=E)) :
    gaugeMatrix Γ g (X*Y) = gaugeMatrix Γ g X * gaugeMatrix Γ g Y := map_mul _ _ _

/-- Physical SU(2) gauge coefficients really are unitary. -/
theorem specialUnitary_left (g : SU2) : star g.val*g.val = 1 := by
  have he := congrArg Subtype.val (inv_mul_cancel g)
  exact he

theorem specialUnitary_right (g : SU2) : g.val*star g.val = 1 := by
  have he := congrArg Subtype.val (mul_inv_cancel g)
  exact he

theorem act_sum {I : Type*} [Fintype I] (f : I → A (E:=E)) (x : preCore (E:=E)) :
    (∑ i, f i).val x = ∑ i, (f i).val x := by
  change ((coreAlgebra (basis E)).val (∑ i, f i)) x = _
  rw [map_sum,LinearMap.sum_apply]
  rfl

/-- Actual entrywise gauge conjugation on the true spin core as a
matrix transformation with the correct oriented endpoints. -/
theorem h_covariance (g : V → SU2) (e : E) :
    gaugeMatrix Γ g (opMat (h e)) =
      lift (A (E:=E)) (g (Γ.source e)).val * opMat (h e) * star (lift (A (E:=E)) (g (Γ.target e)).val) := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (gaugeAlg Γ g (ofWord (basis E) (entryWord e i j))).val x = _
  rw [gaugeAlg_apply]
  have hg := entry_gauge_covariant Γ g e i j ((gaugeCoreEquiv Γ g).symm x)
  change gaugeCore Γ g ((entryWord e i j).forward ((gaugeCoreEquiv Γ g).symm x)) = _ at hg
  have hu : gaugeCore Γ g ((gaugeCoreEquiv Γ g).symm x) = x :=
    (gaugeCoreEquiv Γ g).apply_symm_apply x
  rw [hu] at hg
  change gaugeCore Γ g ((entryWord e i j).forward ((gaugeCoreEquiv Γ g).symm x)) = _
  rw [hg]
  have hh : (lift (A (E:=E)) (g (Γ.source e)).val * opMat (h e) *
      star (lift (A (E:=E)) (g (Γ.target e)).val)) i j =
        ∑ k : Fin 2, ∑ l : Fin 2,
          (algebraMap ℂ (A (E:=E))) ((g (Γ.source e)).val i k) *
           (ofWord (basis E) (entryWord e k l) *
            (algebraMap ℂ (A (E:=E))) (star ((g (Γ.target e)).val j l))) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change _ * (_ * star ((algebraMap ℂ (A (E:=E))) ((g (Γ.target e)).val j l))) = _
    rw [←algebraMap_star_comm]
    rfl
  change _ = ((lift (A (E:=E)) (g (Γ.source e)).val * opMat (h e) *
      star (lift (A (E:=E)) (g (Γ.target e)).val)) i j).val x
  rw [hh,act_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [act_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hs (z : ℂ) : ((algebraMap ℂ (A (E:=E))) z).val =
      z • (1 : End (basis E)) := by
    change (algebraMap ℂ (End (basis E))) z = _
    rw [Module.algebraMap_end_eq_smul_id]
    rfl
  change _ = ((algebraMap ℂ (A (E:=E))) ((g (Γ.source e)).val i k)).val
    ((entryWord e k l).forward (((algebraMap ℂ (A (E:=E))) (star ((g (Γ.target e)).val j l))).val x))
  rw [hs,hs]
  simp [smul_smul,mul_comm]

theorem hi_star (e : E) : opMat (hi e) = star (opMat (h e)) := by
  apply Matrix.ext
  intro i j
  exact ofWord_star (basis E) _

theorem hi_covariance (g : V → SU2) (e : E) :
    gaugeMatrix Γ g (opMat (hi e)) =
      lift (A (E:=E)) (g (Γ.target e)).val * opMat (hi e) * star (lift (A (E:=E)) (g (Γ.source e)).val) := by
  rw [hi_star,gaugeMatrix_star,h_covariance]
  simp [mul_assoc]

def stepWord {x y : V} (s : Γ.Step x y) : WordMat (basis E) :=
  match s with
  | .fwd e => h e
  | .bwd e => hi e

theorem step_covariance (g : V → SU2) {x y : V} (s : Γ.Step x y) :
    gaugeMatrix Γ g (opMat (stepWord Γ s)) =
      lift (A (E:=E)) (g x).val * opMat (stepWord Γ s) * star (lift (A (E:=E)) (g y).val) := by
  cases s with
  | fwd e => exact h_covariance Γ g e
  | bwd e => exact hi_covariance Γ g e

def walkWord {x y : V} (p : Γ.Walk x y) : WordMat (basis E) :=
  match p with
  | .nil _ => diagW (unit (basis E))
  | .cons s r => matMul (stepWord Γ s) (walkWord r)

theorem walk_covariance (g : V → SU2) {x y : V} (p : Γ.Walk x y) :
    gaugeMatrix Γ g (opMat (walkWord Γ p)) =
      lift (A (E:=E)) (g x).val * opMat (walkWord Γ p) * star (lift (A (E:=E)) (g y).val) := by
  induction p with
  | nil x =>
    simp only [walkWord,opMat_diag,ofWord_unit,diagOp]
    change gaugeMatrix Γ g (1:M (E:=E)) = lift (A (E:=E)) (g x).val * 1 * star (lift (A (E:=E)) (g x).val)
    rw [show gaugeMatrix Γ g (1:M (E:=E))=1 from map_one _,mul_one,
      ←lift_star,←lift_mul,specialUnitary_right,lift_one]
  | @cons x y z s r ih =>
    simp only [walkWord,opMat_mul,gaugeMatrix_mul,step_covariance,ih]
    simp only [mul_assoc]
    rw [←mul_assoc (star (lift (A (E:=E)) (g y).val)) (lift (A (E:=E)) (g y).val),
      lifted_unitary _ _ (specialUnitary_left (g y)),one_mul]

theorem loop_covariance (g : V → SU2) (x : V) (p : Γ.Walk x x) :
    gaugeMatrix Γ g (opMat (walkWord Γ p)) =
      gaugeM (A (E:=E)) (g x).val (opMat (walkWord Γ p)) :=
  walk_covariance Γ g p

#print axioms gaugeAlg
#print axioms h_covariance
#print axioms hi_covariance
#print axioms walk_covariance
end
end LQG.Canonical.HLLActualCoreGaugeAction
