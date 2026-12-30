import LQG.SpinFoam.RepairCompactChargeDecomposition

/-! Actual compact K action on the fixed-charge column spaces, with
the inverse-left convention of the homogeneous compact model. The
row representation is the genuine conjugate spin matrix, which is
irreducible by the previously proved SU2 spin irreducibility. -/
noncomputable section
namespace LQG.SpinFoam.CompactCarrier
open MeasureTheory Matrix Complex
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open scoped Matrix InnerProductSpace

def leftK (g:SU2) : Hilbert→ₗᵢ[ℂ]Hilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left H g⁻¹)
def leftCM (g:SU2) (f:FunSpace) : FunSpace :=
  f.comp ⟨fun u=>g⁻¹*u,continuous_const.mul continuous_id⟩

theorem left_embedding (g:SU2) (f:FunSpace) : leftK g (embedding f)=embedding (leftCM g f) := by
  apply Lp.ext
  have hh:=Lp.coeFn_compMeasurePreserving (embedding f) (measurePreserving_mul_left H g⁻¹)
  have hA:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H f
  have hB:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (leftCM g f)
  change (Lp.compMeasurePreserving (fun u:SU2=>g⁻¹*u) (measurePreserving_mul_left H g⁻¹)
    (embedding f):Hilbert)=ᵐ[H] embedding (leftCM g f)
  exact hh.trans (((measurePreserving_mul_left H g⁻¹).quasiMeasurePreserving.ae_eq_comp hA).trans hB.symm)

theorem actual_left_column (g:SU2) (l:ℕ) (i j:I l) :
    leftCM g (coefficientC ⟨l,i,j⟩)=∑ k:I l,D l g⁻¹ i k • coefficientC ⟨l,k,j⟩ := by
  ext u
  change coefficient ⟨l,i,j⟩ (g⁻¹*u)=_
  simp only [coefficient,Dmul,Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,coefficientC,ContinuousMap.coe_mk]
  rfl

theorem actual_left_state (g:SU2) (l:ℕ) (i j:I l) :
    leftK g (state ⟨l,i,j⟩)=∑ k:I l,D l g⁻¹ i k•state ⟨l,k,j⟩ := by
  rw [state,map_smul,left_embedding,actual_left_column,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,state]
  simp only [scale]
  exact smul_comm _ _ _

theorem inverse_spin (g:SU2) (l:ℕ) : D l g⁻¹=(D l g)ᴴ := by
  change (Lightlike.SU2.spinRep l g⁻¹).val=_
  rw [map_inv]
  rfl

def conjugateSpin (l:ℕ) (g:SU2) : Matrix (I l) (I l) ℂ :=
  Matrix.of (fun i j=>star (D l g i j))

theorem actual_left_row_matrix (g:SU2) (l:ℕ) (i j:I l) :
    leftK g (state ⟨l,i,j⟩)=∑ k:I l,conjugateSpin l g k i•state ⟨l,k,j⟩ := by
  rw [actual_left_state,inverse_spin]
  simp only [conjugateSpin,Matrix.of_apply,Matrix.conjTranspose_apply]

/-- The real compact left row representation is irreducible: complex
conjugation transports invariant subspaces to those of the original
verified symmetric-power SU2 representation. -/
theorem actual_left_type_irreducible (l:ℕ) (W:Submodule ℂ (I l→ℂ))
    (hW:∀ g:SU2,∀ v∈W,conjugateSpin l g *ᵥ v∈W) : W=⊥∨W=⊤ := by
  let V : Submodule ℂ (I l→ℂ) := {
    carrier := {v|star v∈W}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb; change star (a+b)∈W; rw [star_add]; exact W.add_mem ha hb
    smul_mem' := by intro c a ha; change star (c•a)∈W; rw [star_smul]; exact W.smul_mem _ ha }
  have hV : Lightlike.SU2.IsInvariant l V := by
    intro g v hv
    change star (D l g *ᵥ v)∈W
    have he : star (D l g *ᵥ v)=conjugateSpin l g *ᵥ star v := by
      ext i
      simp only [Pi.star_apply,Matrix.mulVec,dotProduct,star_sum,star_mul,conjugateSpin,Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [he]
    exact hW g (star v) hv
  rcases Lightlike.SU2.isInvariant_eq_bot_or_eq_top (n:=l) hV with hb|ht
  · left
    apply bot_unique
    intro v hv
    have hv' : star v∈V := by change star (star v)∈W; simpa using hv
    rw [hb,Submodule.mem_bot] at hv'
    rw [Submodule.mem_bot]
    exact star_eq_zero.mp hv'
  · right
    apply top_unique
    intro v _
    have hv' : star v∈V := by rw [ht]; trivial
    change star (star v)∈W at hv'
    simpa using hv'

#print axioms actual_left_row_matrix
#print axioms actual_left_type_irreducible
end LQG.SpinFoam.CompactCarrier
