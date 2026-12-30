import LQG.Kinematics.ProductCylinderHilbert
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
/-! On the actual product sigma-algebra even an uncountable collection of
link frames cannot all enter one complex measurable observable. Each such
observable factors measurably through some countable family of frames.
No countability is imposed on the ambient system of paths or frames. -/
noncomputable section
namespace LQG.Kinematics.Cyl
open MeasureTheory MeasurableSpace
variable {I X : Type*} [MeasurableSpace X]
def restrictTo (S:Set I) (a:I→X) (i:S) := a i.val
@[instance_reducible] def observed (X:Type*) [MeasurableSpace X] (S:Set I) : MeasurableSpace (I→X) :=
  MeasurableSpace.comap (restrictTo S) MeasurableSpace.pi

theorem observed_mono {S T:Set I} (sub:S⊆T) : observed X S ≤ observed X T := by
  intro U h; rcases h with ⟨B,m,rfl⟩
  let first (f:T→X) (i:S) := f ⟨i.val,sub i.property⟩
  have mf : Measurable first := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  exact ⟨first ⁻¹' B,mf m,rfl⟩

theorem measurable_countable_support (U:Set (I→X)) (m:MeasurableSet U) :
    ∃S:Set I,S.Countable ∧ MeasurableSet[observed X S] U := by
  classical
  induction U,m using MeasurableSpace.induction_on_inter
      (generateFrom_measurableCylinders (α:=fun _:I=>X)).symm (isPiSystem_measurableCylinders (α:=fun _:I=>X)) with
  | empty => exact ⟨∅,Set.countable_empty,@MeasurableSet.empty _ (observed X ∅)⟩
  | basic U hu =>
    obtain ⟨J,B,m,rfl⟩ := (mem_measurableCylinders U).mp hu
    exact ⟨(J:Set I),J.countable_toSet,⟨B,m,rfl⟩⟩
  | compl U _ ih =>
    obtain ⟨S,c,m⟩ := ih; exact ⟨S,c,m.compl⟩
  | iUnion U _ _ ih =>
    choose S c m using ih
    exact ⟨⋃i,S i,Set.countable_iUnion c,MeasurableSet.iUnion fun i=>observed_mono (Set.subset_iUnion S i) _ (m i)⟩

theorem countable_factor {Y:Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {f:(I→X)→Y} (m:Measurable f) :
    ∃S:Set I,S.Countable ∧ ∃g:(S→X)→Y,Measurable g ∧ f=g ∘ restrictTo S := by
  classical
  let B := countableGeneratingSet Y
  letI : Countable B := (countable_countableGeneratingSet (α:=Y)).to_subtype
  have each (U:B) := measurable_countable_support (f ⁻¹' U.val)
    (m (measurableSet_countableGeneratingSet U.property))
  choose S c mc using each
  let T := ⋃u:B,S u
  have smaller : @Measurable _ _ (observed X T) _ f := by
    rw [←generateFrom_countableGeneratingSet (α:=Y)]
    apply @measurable_generateFrom (I→X) Y (observed X T) (countableGeneratingSet Y) f
    intro U hu
    exact observed_mono (Set.subset_iUnion S (⟨U,hu⟩:B)) _ (mc _)
  exact ⟨T,Set.countable_iUnion c,smaller.exists_eq_measurable_comp⟩

#print axioms measurable_countable_support
#print axioms countable_factor
end LQG.Kinematics.Cyl
