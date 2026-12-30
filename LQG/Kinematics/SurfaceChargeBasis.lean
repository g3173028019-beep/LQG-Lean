import LQG.Kinematics.SurfaceChargeTotal
import LQG.Kinematics.StrongFluxGenerator
/-! Hilbert basis of half-integral *global* surface charges, with full
multiplicity spaces; no separability or finite-number-of-punctures
assumption on the Hilbert vector. Eigenstates inside each degenerate
charge space have a noncanonical choice of frame. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open MeasureTheory SpinAxis
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)
def fibre (m:ℤ) := (exists_hilbertBasis ℂ (grade n d m)).choose
def localBasis (m:ℤ) : HilbertBasis (fibre n d m) ℂ (grade n d m) :=
  (exists_hilbertBasis ℂ (grade n d m)).choose_spec.choose
abbrev Index := (m:ℤ) × (fibre n d m)
def state (i:Index n d) : GlobalH := (localBasis n d i.1 i.2).val

theorem ortho : Orthonormal ℂ (state n d) := by
  rw [orthonormal_iff_ite]; rintro ⟨m,i⟩ ⟨k,j⟩
  by_cases eq:m=k
  · subst k
    change inner ℂ (localBasis n d m i) (localBasis n d m j)=_
    rw [orthonormal_iff_ite.mp (localBasis n d m).orthonormal]
    by_cases ij:i=j <;> simp [ij]
  · have unequal : (⟨m,i⟩:Index n d)≠⟨k,j⟩:=fun e=>eq (congrArg Sigma.fst e)
    rw [ite_eq_right unequal]; exact orthogonal_grades n d eq _ _

set_option maxHeartbeats 600000 in
theorem invisible (v:GlobalH) (hv:∀i,inner ℂ v (state n d i)=0) : v=0 := by
  apply detects n d; intro m
  let b : HilbertBasis (fibre n d m) ℂ (grade n d m) := localBasis n d m
  let Z : (grade n d m) →L[ℂ] ℂ := (innerSL ℂ v).comp (grade n d m).subtypeL
  have inc : (Submodule.span ℂ (Set.range b))≤Z.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩
    exact hv ⟨m,j⟩
  have all:=(Submodule.span ℂ (Set.range b)).topologicalClosure_minimal inc Z.isClosed_ker
  rw [b.dense_span] at all
  let y : grade n d m := ⟨component n d m v,fun t=>component_eigen n d m t v⟩
  exact all (show y∈(⊤ : Submodule ℂ (grade n d m)) from trivial)

def basis : HilbertBasis (Index n d) ℂ GlobalH :=
  HilbertBasis.mkOfOrthogonalEqBot (ortho n d) (by
    apply eq_bot_iff.mpr; intro v hv; apply invisible n d v; intro i
    exact inner_eq_zero_symm.mp (hv _ (Submodule.subset_span ⟨i,rfl⟩)))
@[simp] theorem basis_apply (i:Index n d) : basis n d i=state n d i := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]

def value (i:Index n d) : ℝ := (i.1:ℝ)/2
theorem evolves (i:Index n d) (t:ℝ) :
    flow n d t (basis n d i)=Flux.oscillator (value n d i) t • basis n d i := by
  rw [basis_apply]
  have eq:=(localBasis n d i.1 i.2).property (t:T)
  rw [A_coe,phase_real] at eq
  have char : Flux.oscillator (value n d i) t=Complex.exp (Complex.I*(i.1:ℂ)*t/2) := by
    unfold Flux.oscillator value; congr 1; push_cast; ring
  rw [char]; exact eq

theorem coefficients (i:Index n d) (t:ℝ) (v:GlobalH) :
    inner ℂ (basis n d i) (flow n d t v) = Flux.oscillator (value n d i) t * inner ℂ (basis n d i) v := by
  have neg:flow n d t (flow n d (-t) (basis n d i))=basis n d i := by rw [←flow_add,add_neg_cancel,flow_zero]
  have adj:=(flow n d t).inner_map_map (flow n d (-t) (basis n d i)) v
  rw [neg,evolves,inner_smul_left] at adj
  have c : starRingEnd ℂ (Flux.oscillator (value n d i) (-t))=Flux.oscillator (value n d i) t := by
    simp [Flux.oscillator,←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
  simpa only [c] using adj

#print axioms basis
#print axioms coefficients
end LQG.Kinematics.Graph.PL.Surface.Charge
