import LQG.Kinematics.DigonDiffClasses
import LQG.Kinematics.AnalyticDiffVacuum
/-! Basis of the spatial rigging form, valid between any pair of
two-carrier loops, including inequivalent full atlas-diffeomorphism
types. Each source state uses its own stabilizer (not a normal subgroup). -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory
open Symmetry (G)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem overlap (m n:ℕ) (L K:Lens) (q:Q L):
    inner ℂ (moved m L q) (ket n K)=(if m=n ∧ position L q=foot K then 1 else 0):=by
  have equiv:shape (push q.out L)=shape K ↔ position L q=foot K:=by
    rw [←index_out];exact Foot.ext_iff.symm
  simp only [moved,gram,equiv]
theorem counted (m n:ℕ) (L K:Lens):HasSum (fun q:Q L=>inner ℂ (moved m L q) (ket n K)) (if m=n ∧ kind L=kind K then 1 else 0):=by
  simp only [overlap]
  by_cases c:m=n
  · subst n;simp only [true_and]
    by_cases h:kind L=kind K
    · obtain ⟨x,e⟩:=(exists_position L K).mpr h
      rw [ite_eq_left h]
      have d:(if position L x=foot K then (1:ℂ) else 0)=1:=ite_eq_left e
      have off (q:Q L) (neq:q≠x):(if position L q=foot K then (1:ℂ) else 0)=0:=ite_eq_right (fun a=>neq ((position_inj L) (a.trans e.symm)))
      simpa only [ite_eq_left e] using (hasSum_single (f:=fun q:Q L=>if position L q=foot K then (1:ℂ) else 0) x off)
    · have off (q:Q L):position L q≠foot K:=fun e=>h ((exists_position L K).mp ⟨q,e⟩)
      simp only [h,off,ite_false];exact hasSum_zero
  · simp only [c,false_and,ite_false];exact hasSum_zero
theorem distinct_translates (L:Lens):Function.Injective (fun t:ℝ=>foot (push (DiffVacuum.shift t) L)):=by
  intro s t h
  have sets:shape (push (DiffVacuum.shift s) L)=shape (push (DiffVacuum.shift t) L):=congrArg Foot.s h
  let A:=push (DiffVacuum.shift s) L;let B:=push (DiffVacuum.shift t) L
  have p:=reordered (a:=⇑A.v) (b:=⇑B.v) (by rw [←vertex_image A,←vertex_image B];exact congrArg (Set.image spatialPoint) sets)
  have hs (u:ℝ) (i:Fin 2):((push (DiffVacuum.shift u) L).v i) 2=(L.v i) 2+u:=by change ((DiffVacuum.shift u).val (L.v i)) 2=_;rw [Symmetry.translate_z];rfl
  rcases p with ⟨x,y⟩|⟨x,y⟩
  · have e:=congrFun x 2;change ((push (DiffVacuum.shift s) L).v 0) 2=((push (DiffVacuum.shift t) L).v 0) 2 at e;rw [hs,hs] at e;linarith
  · have e:=congrFun x 2;have f:=congrFun y 2
    change ((push (DiffVacuum.shift s) L).v 0) 2=((push (DiffVacuum.shift t) L).v 1) 2 at e
    change ((push (DiffVacuum.shift s) L).v 1) 2=((push (DiffVacuum.shift t) L).v 0) 2 at f
    rw [hs,hs] at e f;linarith
#print axioms counted
#print axioms distinct_translates
end LQG.Kinematics.Graph.Curved.Atlas.Digon

