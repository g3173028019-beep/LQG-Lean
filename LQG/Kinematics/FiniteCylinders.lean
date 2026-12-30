import LQG.Kinematics.MatrixCoefficientDensity
import Mathlib.Logic.Function.DependsOn
/-! Uniform density of genuine *finite-coordinate* continuous cylinders on
compact products. The witness descends continuously to its finite projection,
via a continuous section, so it can be evaluated at a finite graph. -/
noncomputable section
namespace LQG.Kinematics.Cyl
variable (I X : Type*) [TopologicalSpace X]
attribute [local instance] Classical.decEq

def finite : StarSubalgebra ℂ C(I → X,ℂ) where
  carrier := {f | ∃ J : Finset I, DependsOn (f : (I→X)→ℂ) (J : Set I)}
  one_mem' := ⟨∅,fun _ _ _ => rfl⟩
  zero_mem' := ⟨∅,fun _ _ _ => rfl⟩
  algebraMap_mem' _ := ⟨∅,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f h ⟨J,hJ⟩ ⟨K,hK⟩; refine ⟨J∪K,?_⟩
    intro x y H; exact congrArg₂ (·+·) (hJ (fun i hi => H i (Finset.mem_union_left _ hi)))
      (hK (fun i hi => H i (Finset.mem_union_right _ hi)))
  mul_mem' := by
    rintro f h ⟨J,hJ⟩ ⟨K,hK⟩; refine ⟨J∪K,?_⟩
    intro x y H; exact congrArg₂ (·*·) (hJ (fun i hi => H i (Finset.mem_union_left _ hi)))
      (hK (fun i hi => H i (Finset.mem_union_right _ hi)))
  star_mem' := by rintro f ⟨J,hJ⟩; exact ⟨J,fun _ _ h => congrArg star (hJ h)⟩

variable {I X} [CompactSpace X]
theorem dense (sep : ∀ x y : X, x≠y → ∃ f : C(X,ℂ), f x ≠ f y) :
    Dense (finite I X : Set C(I→X,ℂ)) := by
  have hs : (finite I X).SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    obtain ⟨f,hf⟩ := sep _ _ hi
    let F : C(I→X,ℂ) := f.comp ⟨fun a => a i,continuous_apply i⟩
    exact ⟨_,⟨F,⟨{i},fun _ _ H => congrArg f (H i (Finset.mem_singleton_self _))⟩,rfl⟩,hf⟩
  rw [dense_iff_closure_eq,← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]; rfl

omit [CompactSpace X] in
theorem descends (x₀ : X) (f : C(I→X,ℂ)) (hf : f ∈ finite I X) :
    ∃ (J : Finset I) (F : C(J→X,ℂ)), ∀ a, f a = F (fun j => a j.val) := by
  obtain ⟨J,hJ⟩ := hf
  let sectionMap (v : J→X) (i : I) := if hi : i∈J then v ⟨i,hi⟩ else x₀
  have hc : Continuous sectionMap := by
    apply continuous_pi; intro i
    by_cases hi : i∈J
    · simpa only [sectionMap,dite_eq_left hi] using (continuous_apply (⟨i,hi⟩:J))
    · simpa only [sectionMap,dite_eq_right hi] using (continuous_const (y:=x₀) : Continuous (fun _:J→X => x₀))
  exact ⟨J,f.comp ⟨sectionMap,hc⟩,fun a => hJ (fun i hi => by change i ∈ J at hi; simp [sectionMap,hi])⟩

#print axioms dense
#print axioms descends
end LQG.Kinematics.Cyl
