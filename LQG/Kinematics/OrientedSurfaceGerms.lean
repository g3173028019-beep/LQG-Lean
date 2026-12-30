import LQG.Kinematics.AnalyticFluxPulse
/-! Surface flux depends on the physical cooriented level and not on
the analytic defining function chosen to describe it. This includes
positive spatial reweighting and higher-order odd zeros: implicitly
assuming the gradient is nonzero would miss the latter. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL Set Filter
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 30000
structure OrientedEq (S T:Level):Prop where
  zero : ∀p,S.F p=0 ↔ T.F p=0
  pos : ∀p,0<S.F p ↔ 0<T.F p
namespace OrientedEq
variable {S T:Level} (e:OrientedEq S T)
include e
theorem onCarrier (c:AnalyticCurve):contained S c ↔ contained T c:=by
  change (height S c=fun _:ℝ=>0) ↔ (height T c=fun _:ℝ=>0)
  exact ⟨fun h=>funext (fun t=>(e.zero (aSite c t)).mp (congrFun h t)),fun h=>funext (fun t=>(e.zero (aSite c t)).mpr (congrFun h t))⟩
theorem contact (q:Request):contacts S q=contacts T q:=by
  by_cases s:contained S q.1
  · have t:= (e.onCarrier q.1).mp s
    simp only [contacts,dif_pos s,dif_pos t]
  · have t:¬contained T q.1:=mt (e.onCarrier q.1).mpr s
    exact Finset.ext (fun u=>((is_contact (q:=q) (t:=u) s).trans ((and_congr Iff.rfl (e.zero (aSite q.1 u))).trans (is_contact (q:=q) (t:=u) t).symm)))
theorem left (c:AnalyticCurve) (p:ℝ):plusLeft S c p ↔ plusLeft T c p:=
  eventually_congr (Filter.Eventually.of_forall (fun t=>e.pos (aSite c t)))
theorem right (c:AnalyticCurve) (p:ℝ):plusRight S c p ↔ plusRight T c p:=
  eventually_congr (Filter.Eventually.of_forall (fun t=>e.pos (aSite c t)))
theorem active (p:ℝ) (i:Flags):Flux.active S p i ↔ Flux.active T p i:=
  and_congr (not_congr (e.onCarrier i.1)) (and_congr (e.zero (aSite i.1 p))
    (or_congr (and_congr Iff.rfl (e.left i.1 p)) (and_congr Iff.rfl (e.right i.1 p))))
#print axioms contact
#print axioms active
end OrientedEq
end LQG.Kinematics.Graph.Curved.GeneralSurface
