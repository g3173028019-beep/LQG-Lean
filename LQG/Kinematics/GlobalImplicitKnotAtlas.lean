import LQG.Kinematics.ClosedAmbientAnalyticCarrierAtlas
/-! Finite-refinability of closed analytic carriers is not an unknot-only
fact. A compact globally real-analytic parametrization with an exact
global analytic zero-set description suffices, for ANY knot type which
admits such data. The condition is preserved by every admissible ambient
analytic diffeomorphism. No theorem that all analytic knots have this
global description is being assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot
open Set PL
set_option backward.isDefEq.respectTransparency false
structure Model where
  run:ℝ→Point
  cut:Point→ℝ
  analytic_run:AnalyticOnNhd ℝ run univ
  analytic_cut:AnalyticOnNhd ℝ cut univ
  window:Set ℝ
  compact_window:IsCompact window
  full:run '' window={p|cut p=0}
  lies:∀s,cut (run s)=0
  infinite:(run '' window).Infinite
def support (A:Model):Set Point:={p|A.cut p=0}
theorem compact (A:Model):IsCompact (support A):=by
  rw [←A.full]
  exact A.compact_window.image (continuousOn_univ.mp A.analytic_run.continuousOn)
theorem curve_infinite (A:Model):(support A).Infinite:=A.full ▸ A.infinite
def transported (F:Diff) (A:Model):Model where
  run:=F.val ∘ A.run
  cut:=A.cut ∘ F.val.symm
  analytic_run:=F.property.1.comp A.analytic_run (mapsTo_univ _ _)
  analytic_cut:=A.analytic_cut.comp F.property.2 (mapsTo_univ _ _)
  window:=A.window
  compact_window:=A.compact_window
  full:=by
    rw [←image_image,A.full];ext p
    constructor
    · rintro ⟨x,h,rfl⟩;change A.cut (F.val.symm (F.val x))=0;simpa only [F.val.symm_apply_apply] using h
    · intro h;exact ⟨F.val.symm p,h,F.val.apply_symm_apply _⟩
  lies s:=by change A.cut (F.val.symm (F.val (A.run s)))=0;rw [F.val.symm_apply_apply];exact A.lies s
  infinite:=by rw [←image_image];exact A.infinite.image F.val.injective.injOn
theorem moved_support (F:Diff) (A:Model):support (transported F A)=F.val '' support A:=by
  rw [←(transported F A).full,←A.full];exact (image_image ..).symm
theorem finite_hits (j:ℝ→Point) (hj:AnalyticOnNhd ℝ j univ) (B:Model)
    (notContained:¬range j⊆support B) {K:Set ℝ} (k:IsCompact K):
    {s|s∈K ∧ j s∈support B}.Finite:=by
  have diff:B.cut ∘ j≠fun _=>0:=by
    intro h;apply notContained;rintro _ ⟨t,rfl⟩;exact congrFun h t
  exact Curved.analytic_coincidences (B.analytic_cut.comp hj (mapsTo_univ _ _)) analyticOnNhd_const diff k
private theorem one_side {A B:Model} (h:¬support A⊆support B):(support A∩support B).Finite:=by
  have nr:¬range A.run⊆support B:=by
    intro n;apply h;rw [←A.full];exact (image_subset_range ..).trans n
  apply ((finite_hits A.run A.analytic_run B nr A.compact_window).image A.run).subset
  rintro p ⟨a,b⟩;rw [←A.full] at a;obtain ⟨s,hs,rfl⟩:=a;exact ⟨s,⟨hs,b⟩,rfl⟩
theorem finite_intersection {A B:Model} (ne:support A≠support B):(support A∩support B).Finite:=by
  by_cases s:support A⊆support B
  · rw [inter_comm];exact one_side (fun b=>ne (Subset.antisymm s b))
  · exact one_side s
theorem no_containment {A B:Model} (sub:support A⊆support B):support A=support B:=by
  by_contra ne;apply curve_infinite A;exact (finite_intersection ne).subset (fun x hx=>⟨hx,sub hx⟩)
theorem open_line_hits (j:Chart) (B:Model) {K:Set ℝ} (k:IsCompact K):
    {s|s∈K ∧ j.path s∈support B}.Finite:=
  finite_hits j.path j.analytic_path B (CircleCrossings.not_in_compact j (compact B)) k

def round:Model where
  run:=CircleCrossings.ClosedAtlas.arc
  cut p:=(p 0^2+p 1^2-1)^2+p 2^2
  analytic_run:=CircleCrossings.ClosedAtlas.arc_analytic
  analytic_cut:=by
    intro p _
    have ev (i:Fin 3):AnalyticAt ℝ (fun q:Point=>q i) p:=(LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).toContinuousLinearMap.analyticAt p
    exact (((ev 0).pow 2).add ((ev 1).pow 2)).sub analyticAt_const |>.pow 2 |>.add ((ev 2).pow 2)
  window:=CircleCrossings.ClosedAtlas.window
  compact_window:=isCompact_Icc
  full:=by rw [CircleCrossings.ClosedAtlas.covered];ext p;change (p 0^2+p 1^2=1 ∧ p 2=0) ↔ (p 0^2+p 1^2-1)^2+p 2^2=0;constructor
           · rintro ⟨a,b⟩;simp [a,b]
           · intro e;constructor <;> nlinarith [sq_nonneg (p 0^2+p 1^2-1),sq_nonneg (p 2)]
  lies t:=by obtain ⟨a,b⟩:=CircleCrossings.ClosedAtlas.arc_circle t;simp [a,b]
  infinite:=by rw [CircleCrossings.ClosedAtlas.covered];exact CircleCrossings.ClosedAtlas.circle_infinite
#print axioms finite_intersection
#print axioms open_line_hits
end LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot
