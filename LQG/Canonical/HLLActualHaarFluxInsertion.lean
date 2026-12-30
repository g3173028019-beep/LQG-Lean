import LQG.Canonical.HLLActualHaarHolonomyNorm
import LQG.Kinematics.SpinCartesianFlux

/-! The literal invariant derivative of each normalized all-spin Haar
basis vector, hence the genuine angular-momentum commutator with a
fundamental word. Both endpoints use the original SU(2) left/right
action, not a formal matrix insertion unrelated to the wavefunction. -/
namespace LQG.Canonical.HLLActualHaarFluxInsertion
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.Graph.SpinAxis
open LQG.Kinematics.Graph.VectorFlux
open HLLActualGaussSpinCore HLLActualHaarHolonomyWord HLLActualGaugeHolonomyCovariance
open HLLActualHaarHolonomyNorm ReducedDustSpinCore
open Matrix MeasureTheory
noncomputable section
attribute [local instance] Classical.decEq
variable {E : Type} [Fintype E]

theorem D_kick_source (n : ℕ) (c : Cartesian) (u : SU2) (i j : Fin (n+1)) :
    HasDerivAt (fun t => D n (kick .source (direction c) t u) i j)
      (((Complex.I • J n c)*D n u) i j) 0 := by
  simp only [kick,Dmul]
  exact tan_rmul (spin_rotation_derivative n c) (D n u) i j

theorem D_kick_target (n : ℕ) (c : Cartesian) (u : SU2) (i j : Fin (n+1)) :
    HasDerivAt (fun t => D n (kick .target (direction c) t u) i j)
      ((-(D n u*(Complex.I • J n c))) i j) 0 := by
  have h : HasDerivAt (fun t=>D n (u*curve (direction c) t) i j)
      ((D n u*(Complex.I • J n c)) i j) 0 := by
    simp only [Dmul]
    exact tan_lmul (spin_rotation_derivative n c) (D n u) i j
  have hh := h.scomp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (neg_zero.symm)
  simpa only [kick,Function.comp_def,Matrix.neg_apply,neg_one_smul] using hh

theorem coefficient_dom (η : Endpoint) (c : Cartesian) (e : E) (s : E→Label) :
    Dom η (direction c) e (graphCoefficient E s) := by
  intro a
  change DifferentiableAt ℝ (fun t=>∏ f, coefficient (s f) (evolve η (direction c) e t a f)) 0
  apply DifferentiableAt.fun_finsetProd
  intro f _
  by_cases hf : f=e
  · subst f
    cases η
    · simpa only [evolve,ite_true,coefficient] using
        (D_kick_source (s e).twiceJ c (a e) (s e).src (s e).tgt).differentiableAt
    · simpa only [evolve,ite_true,coefficient] using
        (D_kick_target (s e).twiceJ c (a e) (s e).src (s e).tgt).differentiableAt
  · simpa only [evolve,if_neg hf] using
      (differentiableAt_const (c:=coefficient (s f) (a f)) : DifferentiableAt ℝ (fun _ : ℝ=>coefficient (s f) (a f)) 0)

theorem repr_dom (η : Endpoint) (c : Cartesian) (e : E) (x : preCore (E:=E)) :
    Dom η (direction c) e (reprCore x) := by
  -- Execute span induction on the algebraic basis of the true core.
  let S : Submodule ℂ (preCore (E:=E)) := {
    carrier := {x | Dom η (direction c) e (reprCore x)}
    zero_mem' := by simp [Dom]
    add_mem' := by
      intro x y hx hy
      intro a
      simpa only [map_add,ContinuousMap.add_apply] using (hx a).fun_add (hy a)
    smul_mem' := by
      intro z x hx a
      simpa only [map_smul,ContinuousMap.smul_apply] using (hx a).fun_const_smul z
  }
  have hS : ⊤≤S := by
    rw [←(spinBasis (basis E)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change Dom η (direction c) e (reprCore (spinBasis (basis E) s))
    rw [reprCore,Module.Basis.constr_basis]
    intro a
    exact (coefficient_dom η c e s a).const_smul _
  exact hS (show x∈(⊤:Submodule ℂ (preCore (E:=E))) from trivial)

theorem actual_repr_product (e : E) (i j : Fin 2) (x : preCore (E:=E)) :
    reprCore ((entryWord e i j).forward x)=edgeEntry E e i j * reprCore x := by
  letI : Measure.IsOpenPosMeasure (graphHaar E):=inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi (fun _:E=>H)))
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) (graphHaar E)
  change embed (reprCore ((entryWord e i j).forward x))=_
  rw [reprCore_embed,entry_rep e i j x (reprCore x) (reprCore_embed x)]

theorem actual_commutator (η : Endpoint) (c : Cartesian) (e f : E) (i j : Fin 2)
    (x : preCore (E:=E)) (a : E→SU2) :
    X η (direction c) e (reprCore ((entryWord f i j).forward x)) a -
      (edgeEntry E f i j a)*X η (direction c) e (reprCore x) a =
    (if f=e then insertion η (direction c) (a f) i j else 0)*reprCore x a := by
  rw [actual_repr_product]
  exact matrix_commutator η (direction c) e f i j (repr_dom η c e x) a

theorem actual_commutator_bound (η : Endpoint) (c : Cartesian) (e f : E) (i j : Fin 2)
    (x : preCore (E:=E)) (a : E→SU2) :
    ‖X η (direction c) e (reprCore ((entryWord f i j).forward x)) a -
      (edgeEntry E f i j a)*X η (direction c) e (reprCore x) a‖≤
      (∑ k : Fin 2,∑ l : Fin 2,‖generator (direction c) k l‖)*‖reprCore x a‖ := by
  rw [actual_commutator,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  split
  · exact insertion_bound η (direction c) _ i j
  · simp only [norm_zero]
    positivity

#print axioms D_kick_source
#print axioms D_kick_target
#print axioms actual_commutator
#print axioms actual_commutator_bound
end
end LQG.Canonical.HLLActualHaarFluxInsertion
