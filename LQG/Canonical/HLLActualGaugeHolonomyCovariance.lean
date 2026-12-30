import LQG.Canonical.HLLActualHaarHolonomyWord
import LQG.Canonical.HLLFiniteCoreStarAlgebra
import LQG.Canonical.HLLGaugeMatrixAlgebra

/-! Exact original HLL fundamental holonomy covariance on the actual
pre-Gauss Haar spin span. The actual graph gauge pullback acts on the
same finite core and the matrix equality is obtained from pointwise
matrix multiplication after showing the true operator is multiplication
of continuous representatives. -/
namespace LQG.Canonical.HLLActualGaugeHolonomyCovariance
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

/-- A canonical finite-spin continuous representative (linear extension
of the actual normalized representation coefficient). -/
def reprCore : preCore (E := E) →ₗ[ℂ] C(E → SU2,ℂ) :=
  (spinBasis (basis E)).constr ℂ (fun s => scale E s • graphCoefficient E s)

theorem reprCore_embed (x : preCore (E := E)) : embed (reprCore x) = x.val := by
  have he : (embed (E := E)).toLinearMap.comp reprCore = (preCore (E := E)).subtype := by
    apply (spinBasis (basis E)).ext
    intro s
    change embed ((spinBasis (basis E)).constr ℂ _ (spinBasis (basis E) s)) = (spinBasis (basis E) s).val
    rw [Module.Basis.constr_basis, map_smul, spinBasis_coe, basis_apply]
    rfl
  exact congrArg (fun f : preCore (E := E) →ₗ[ℂ] Space E => f x) he

/-- Multiplication by a continuous bounded edge-entry factor respects
actual Haar L² classes, so representative choice cannot change this
operator action. -/
theorem embed_mul_congr (m f h : C(E → SU2,ℂ))
    (he : embed f = embed h) : embed (m*f) = embed (m*h) := by
  apply Lp.ext
  have ha := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) f
  have hb := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) h
  have hc : f =ᵐ[graphHaar E] h := ha.symm.trans (he ▸ hb)
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) (m*f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) (m*h),hc] with a ha hb ht
  rw [ha,hb]
  change m a * f a = m a * h a
  rw [ht]

def multiplyC (m : C(E → SU2,ℂ)) : C(E → SU2,ℂ) →ₗ[ℂ] C(E → SU2,ℂ) where
  toFun f := m*f
  map_add' f h := mul_add _ _ _
  map_smul' c f := mul_smul_comm _ _ _

/-- Actual native holonomy word equals multiplication on all finite
spin vectors, not only its queried basis columns. -/
theorem entry_rep (e : E) (i j : Fin 2) (x : preCore (E := E))
    (f : C(E → SU2,ℂ)) (hf : embed f = x.val) :
    ((entryWord e i j).forward x : Space E) = embed (edgeEntry E e i j * f) := by
  have he : (preCore (E := E)).subtype.comp (entryWord e i j).forward =
      (embed (E := E)).toLinearMap.comp ((multiplyC (edgeEntry E e i j)).comp reprCore) := by
    apply (spinBasis (basis E)).ext
    intro s
    change ((entryWord e i j).forward (spinBasis (basis E) s) : Space E) =
      embed (edgeEntry E e i j * ((spinBasis (basis E)).constr ℂ _ (spinBasis (basis E) s)))
    rw [entryWord_basis,Module.Basis.constr_basis,mul_smul_comm,map_smul]
    rfl
  have hact := congrArg (fun T : preCore (E := E) →ₗ[ℂ] Space E => T x) he
  change ((entryWord e i j).forward x : Space E) = embed (edgeEntry E e i j * reprCore x) at hact
  exact hact.trans (embed_mul_congr _ _ _ ((reprCore_embed x).trans hf.symm))

/-- Similarly the true inverse-orientation entry is multiplication by
complex conjugate of the transposed original entry. -/
theorem adj_entry_rep (e : E) (i j : Fin 2) (x : preCore (E := E))
    (f : C(E → SU2,ℂ)) (hf : embed f = x.val) :
    ((entryWord e i j).backward x : Space E) = embed (star (edgeEntry E e i j) * f) := by
  have he : (preCore (E := E)).subtype.comp (entryWord e i j).backward =
      (embed (E := E)).toLinearMap.comp ((multiplyC (star (edgeEntry E e i j))).comp reprCore) := by
    apply (spinBasis (basis E)).ext
    intro s
    change ((entryWord e i j).backward (spinBasis (basis E) s) : Space E) =
      embed (star (edgeEntry E e i j) * ((spinBasis (basis E)).constr ℂ _ (spinBasis (basis E) s)))
    rw [entryWord_adj_basis,Module.Basis.constr_basis,mul_smul_comm,map_smul]
    rfl
  have hact := congrArg (fun T : preCore (E := E) →ₗ[ℂ] Space E => T x) he
  change ((entryWord e i j).backward x : Space E) = embed (star (edgeEntry E e i j) * reprCore x) at hact
  exact hact.trans (embed_mul_congr _ _ _ ((reprCore_embed x).trans hf.symm))

/-- The actual source-target gauge matrix law for raw edge entries,
in the fixed orientation convention of `Graph.gauge`. -/
theorem pointwise_entry_gauge (g : V → SU2) (a : E → SU2) (e : E) (i j : Fin 2) :
    edgeEntry E e i j (Γ.gauge g a) =
      ∑ k : Fin 2, ∑ l : Fin 2,
        ((g (Γ.source e)).val i k * star ((g (Γ.target e)).val j l))*edgeEntry E e k l a := by
  change ((g (Γ.source e)).val * (a e).val * star (g (Γ.target e)).val) i j = _
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.star_apply]
  change (g (Γ.source e)).val i k * ((a e).val k l * star ((g (Γ.target e)).val j l)) = _
  change (g (Γ.source e)).val i k * ((a e).val k l * star ((g (Γ.target e)).val j l)) = (g (Γ.source e)).val i k * star ((g (Γ.target e)).val j l) * (a e).val k l
  ring

/-- Real HLL fundamental multiplication transforms under the actual
Haar gauge isometry on every finite-spin state. -/
theorem entry_gauge_covariant (g : V → SU2) (e : E) (i j : Fin 2) (x : preCore (E := E)) :
    gaugeCore Γ g ((entryWord e i j).forward x) =
      ∑ k : Fin 2, ∑ l : Fin 2, ((g (Γ.source e)).val i k * star ((g (Γ.target e)).val j l)) •
        (entryWord e k l).forward (gaugeCore Γ g x) := by
  apply Subtype.ext
  simp only [gaugeCore_value,Submodule.coe_sum,Submodule.coe_smul]
  let f := reprCore x
  have hf : embed f=x.val := reprCore_embed x
  rw [entry_rep e i j x f hf,Γ.gaugeL2_embed]
  have hg : embed (Γ.orbit f g) = (gaugeCore Γ g x : Space E) := by
    rw [gaugeCore_value,← hf,Γ.gaugeL2_embed]
  simp_rw [entry_rep _ _ _ _ (Γ.orbit f g) hg]
  simp only [← map_smul,← map_sum]
  apply congrArg (embed (E := E))
  ext a
  change edgeEntry E e i j (Γ.gauge g a) * f (Γ.gauge g a) = _
  rw [pointwise_entry_gauge Γ g a e i j,Finset.sum_mul]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
  simp_rw [Finset.sum_mul,mul_assoc]
  rfl

#print axioms reprCore_embed
#print axioms embed_mul_congr
#print axioms entry_rep
#print axioms adj_entry_rep
#print axioms pointwise_entry_gauge
#print axioms entry_gauge_covariant
end
end LQG.Canonical.HLLActualGaugeHolonomyCovariance
