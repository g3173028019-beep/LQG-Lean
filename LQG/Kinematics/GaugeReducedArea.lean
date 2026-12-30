import LQG.Kinematics.InvariantSpinBasis
import LQG.Kinematics.TransverseArea
import LQG.Kinematics.RestrictionByModes
/-! Gauss reduction of arbitrary real spin-dependent unbounded observables.
For transverse area this proves the full domain restriction and strong
commutation with the Gauss projector, not simply a formula on eigenstates.
No assumption that every unconstrained spin sector survives is made. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Block
open PW LQG.Kinematics.Diagonal
open scoped LinearPMap InnerProductSpace
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)
variable (w : (E→ℕ) → ℝ)
def ambient := op (basis E) (fun s => w (fun e => (s e).twiceJ))
def reduced := op (gaussBasis Γ) (fun s => w s.1)

theorem block_eigen (n : E→ℕ) (z : sector Γ n) :
    ((z.val.val),(w n:ℂ) • z.val.val) ∈ (ambient w).graph := by
  let A := ambient w
  let L := (LinearMap.id : Space E →ₗ[ℂ] Space E).prod ((w n:ℂ) • LinearMap.id)
  let B := A.graph.comap L
  have raw (i : Indices n) : mode n i ∈ B := by
    let s := labels n i
    let u := fun t : E→Label => w (fun e => (t e).twiceJ)
    have hr := (op (basis E) u).mem_graph ⟨basis E s,mode_mem (basis E) u s⟩
    rw [mode_eval] at hr
    change (mode n i,(w n:ℂ) • mode n i) ∈ A.graph
    simpa only [A,ambient,mode,u,s,labels,basis_apply] using hr
  have phys (i : Indices n) : (projected Γ n i).val ∈ B := by
    rw [projected_expansion]; exact B.sum_mem (fun q _ => B.smul_mem _ (raw q))
  have all : sector Γ n ≤ B.comap Γ.gaussSpace.subtype := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact phys i
  exact all z.property

theorem frame_eigen (i : Index Γ) : ((gaussBasis Γ i).val,(w i.1:ℂ) • (gaussBasis Γ i).val) ∈ (ambient w).graph := by
  rw [gaussBasis_apply]; exact block_eigen Γ w i.1 (frame Γ i.1 i.2)
theorem exact_domain (x : Γ.gaussSpace) : x.val ∈ (ambient w).domain ↔ x ∈ (reduced Γ w).domain :=
  exact_restriction Γ.gaussSpace (ambient w) (Diagonal.selfAdjoint _ _) (gaussBasis Γ) _ (frame_eigen Γ w) x
theorem same_action (x : (reduced Γ w).domain) :
    (x.val.val,((reduced Γ w) x).val) ∈ (ambient w).graph :=
  lift_graph Γ.gaussSpace (ambient w) (Diagonal.selfAdjoint _ _) (gaussBasis Γ) _ (frame_eigen Γ w) x
theorem commutes_with_gauss (x : (ambient w).domain) :
    (Γ.gaussSpace.starProjection x.val,Γ.gaussSpace.starProjection ((ambient w) x)) ∈ (ambient w).graph :=
  preserves_domain_and_commutes Γ.gaussSpace (ambient w) (Diagonal.selfAdjoint _ _) (gaussBasis Γ) _ (frame_eigen Γ w) x

def areaValue (p : Finset E) (k : ℝ) (n : E→ℕ) := k * ∑ e ∈ p, Real.sqrt (Area.rad (n e))
def gaussArea (p : Finset E) (k : ℝ) := reduced Γ (areaValue p k)
theorem true_area_restriction (p : Finset E) (k : ℝ) (x : Γ.gaussSpace) :
    x.val ∈ (Area.observable p k).domain ↔ x ∈ (gaussArea Γ p k).domain := exact_domain Γ (areaValue p k) x
theorem unbounded_area_commutes (p : Finset E) (k : ℝ) (x : (Area.observable p k).domain) :
    (Γ.gaussSpace.starProjection x.val, Γ.gaussSpace.starProjection (Area.observable p k x)) ∈ (Area.observable p k).graph :=
  commutes_with_gauss Γ (areaValue p k) x
theorem gauss_area_selfAdjoint (p : Finset E) (k : ℝ) : IsSelfAdjoint (gaussArea Γ p k) := Diagonal.selfAdjoint _ _

#print axioms block_eigen
#print axioms exact_domain
#print axioms true_area_restriction
#print axioms unbounded_area_commutes
end LQG.Kinematics.Graph.Spin.Block
