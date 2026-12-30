import LQG.Kinematics.SpatialTranslations
import LQG.Kinematics.CountableObservations
import Mathlib.Probability.Independence.Integration
/-! Countable-support mechanism behind discontinuous geometric translations.
For any two measurable observables (not just cylinders), all but at most
countably many vertical translations make the two observables statistically
independent under the PL AL law. This statement does not assert statistical
independence for every shift, or mixing with a uniform rate. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open LQG.Kinematics.Graph.Infinite (edgeLaw)
open LQG.Kinematics.Cyl
set_option backward.isDefEq.respectTransparency false

def badShifts (S T : Set Flag) : Set ℝ :=
  (fun q:Flag×Flag=>q.2.2 2-q.1.2 2) '' (S ×ˢ T)
theorem bad_countable {S T:Set Flag} (a:S.Countable) (b:T.Countable) : (badShifts S T).Countable :=
  (a.prod b).image _
theorem height_shift (t:ℝ) (i:Flag) : (flagMap (shiftZ t) i).2 2=t+i.2 2 := by
  simp [flagMap,shiftZ]; rfl
theorem missed {t:ℝ} {S T:Set Flag} (safe:t∉badShifts S T) :
    Disjoint ((flagMap (shiftZ t)) '' S) T := by
  apply Set.disjoint_left.mpr; rintro _ ⟨i,hi,rfl⟩ ht
  exact safe ⟨(i,flagMap (shiftZ t) i),⟨hi,ht⟩,by simp [height_shift]⟩

theorem frame_independence (f g:Frames→ℂ) (mf:Measurable f) (mg:Measurable g) :
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ pullFrames (shiftZ t)) g (edgeLaw Flag) := by
  obtain ⟨S,cs,F,mF,eqF⟩ := countable_factor mf
  obtain ⟨T,ct,G,mG,eqG⟩ := countable_factor mg
  refine ⟨badShifts S T,bad_countable cs ct,?_⟩; intro t safe
  let A := flagMap (shiftZ t) '' S
  let project (a:A→SU2) (i:S) := a ⟨flagMap (shiftZ t) i.val,Set.mem_image_of_mem _ i.property⟩
  have mp : Measurable project := measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have dis := iIndepFun.indepFun_set A T (missed safe)
    (iIndepFun_infinitePi (P:=fun _:Flag=>H) (X:=fun _ (x:SU2)=>x) (fun _=>measurable_id))
    (fun i=>measurable_pi_apply i)
  rw [eqF,eqG]
  exact dis.comp (mF.comp mp) mG

theorem observable_independence (f g:(Segment→SU2)→ℂ) (mf:Measurable f) (mg:Measurable g) :
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ moved t) g law := by
  obtain ⟨B,cb,h⟩ := frame_independence (f ∘ field) (g ∘ field) (mf.comp measurable_field) (mg.comp measurable_field)
  refine ⟨B,cb,?_⟩; intro t safe
  have same : (f ∘ moved t) ∘ field=(f ∘ field) ∘ pullFrames (shiftZ t) := by
    funext a; exact congrArg f (funext fun s=>(affine_field (shiftZ t) a s.1 s.2).symm)
  have joint : IndepFun ((f ∘ moved t) ∘ field) (g ∘ field) (edgeLaw Flag) := same ▸ h t safe
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr; intro s r ms mr
  have m1 : MeasurableSet ((f ∘ moved t) ⁻¹' s) := (mf.comp (affine_invariance (shiftZ t)).measurable) ms
  have m2 := mg mr
  rw [law,Measure.map_apply measurable_field (m1.inter m2),Measure.map_apply measurable_field m1,
    Measure.map_apply measurable_field m2]
  exact joint.measure_inter_preimage_eq_mul s r ms mr

#print axioms frame_independence
#print axioms observable_independence
end LQG.Kinematics.Graph.PL.Wilson
