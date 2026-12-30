import LQG.Kinematics.FiniteAnalyticLineCrossings
import LQG.Kinematics.ClosedAnalyticCircleTransport
/-! An actual embedded circular carrier is new: it is not a subarc
relabeling of any single global retractable analytic line. Finite
spatial graph refinements that contain both kinds of edges can cut at
their intersections. This remains true after any intrinsic analytic
ambient diffeomorphism acts on the circle. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.CircleCrossings
open PL Set Filter
set_option backward.isDefEq.respectTransparency false
def circle : Set Point := {p | p 0^2+p 1^2=1 ∧ p 2=0}
def embedded (s : ℝ) : Point := ![(ClosedCircle.point s).1,
    (ClosedCircle.point s).2.1,(ClosedCircle.point s).2.2]
theorem on_circle (s : ℝ) : embedded s ∈ circle :=
  ⟨ClosedCircle.point_on_circle s,rfl⟩

theorem not_in_compact (j : Chart) {B : Set Point} (hb : IsCompact B) :
    ¬Set.range j.path ⊆ B := by
  intro h
  obtain ⟨M,hM⟩ := hb.bddAbove_image (continuousOn_univ.mp j.analytic_clock.continuousOn).continuousOn
  have eq : j.clock (j.path (M+1)) ≤ M := hM (mem_image_of_mem _ (h (mem_range_self _)))
  rw [j.read] at eq;linarith

private theorem in_cube {p : Point} (h : p ∈ circle) :
    p ∈ Icc (fun _ : Fin 3 => (-1 : ℝ)) (fun _ => 1) := by
  rcases h with ⟨hor,ver⟩
  constructor <;> intro i <;> fin_cases i
  all_goals change _ ≤ _
  all_goals first | exact le_of_eq (by assumption) |
    nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 0+1),sq_nonneg (p 0-1),sq_nonneg (p 1+1),sq_nonneg (p 1-1)]

theorem circle_intersections (j : Chart) {K : Set ℝ} (hk : IsCompact K) :
    Set.Finite {t | t∈K ∧ j.path t ∈ circle} := by
  let f : ℝ→ℝ := fun t=>j.path t 0^2+j.path t 1^2
  let g : ℝ→ℝ := fun t=>j.path t 2
  have ca (i : Fin 3) : AnalyticOnNhd ℝ (fun t=>j.path t i) univ :=
    fun t ht=>analyticAt_pi_iff.mp (j.analytic_path t ht) i
  have a : AnalyticOnNhd ℝ f univ := ((ca 0).pow 2).add ((ca 1).pow 2)
  by_cases x : f=(fun _=>1)
  · have y : g≠(fun _=>0) := by
      intro e
      apply not_in_compact j (B:=Icc (fun _ : Fin 3=>(-1:ℝ)) (fun _=>1)) isCompact_Icc
      rintro _ ⟨t,rfl⟩
      exact in_cube ⟨congrFun x t,congrFun e t⟩
    apply (Curved.analytic_coincidences (ca 2) analyticOnNhd_const y hk).subset
    exact fun t h=>⟨h.1,h.2.2⟩
  · apply (Curved.analytic_coincidences a analyticOnNhd_const x hk).subset
    exact fun t h=>⟨h.1,h.2.1⟩

theorem moved_circle (F : Diff) (c : Carrier) {K : Set ℝ} (hk : IsCompact K) :
    Set.Finite {t | t∈K ∧ (chart c).path t ∈ F.val '' circle} := by
  apply (circle_intersections ((chart c).image F⁻¹) hk).subset
  rintro t ⟨inside,p,hp,e⟩
  refine ⟨inside,?_⟩
  change F.val.symm ((chart c).path t) ∈ circle
  rw [←e,F.val.symm_apply_apply]
  exact hp
#print axioms not_in_compact
#print axioms circle_intersections
#print axioms moved_circle
end LQG.Kinematics.Graph.AnalyticLines.CircleCrossings
