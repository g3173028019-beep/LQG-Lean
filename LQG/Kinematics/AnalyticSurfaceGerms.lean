import LQG.Kinematics.CurvedCommonCuts
import LQG.Kinematics.FluxPlaneCut
import Mathlib.Analysis.Analytic.Constructions
/-! A geometric adaptation criterion for flux actions, for real analytic
defining functions of surfaces, not only coordinate planes or monotone
arcs. An entire carrier lying in the level set is separated from proper
isolated intersections. Tangencies need not be transverse. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open Filter PL Set
open scoped Topology
structure Level where
  F:Point→ℝ
  analytic:AnalyticOnNhd ℝ F univ
def height (S:Level) (c:AnalyticCurve):ℝ→ℝ:=S.F ∘ aSite c
theorem site_analytic (c:AnalyticCurve):AnalyticOnNhd ℝ (aSite c) univ:=by
  intro t ht
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_id
  · exact c.yAnalytic t ht
  · exact c.zAnalytic t ht
theorem height_analytic (S:Level) (c:AnalyticCurve):AnalyticOnNhd ℝ (height S c) univ:=
  fun t ht=>(S.analytic (aSite c t) (mem_univ _)).comp (site_analytic c t ht)
def levelOfPlane (n:Surface.Plane):Level where
  F:=n
  analytic:=by
    intro x _
    rw [n.decomp]
    exact (n.linear.toContinuousLinearMap.analyticAt _).add analyticAt_const
def contained (S:Level) (c:AnalyticCurve):Prop:=height S c=fun _=>0
theorem contact_finite (S:Level) (c:AnalyticCurve) (h:¬contained S c) {K:Set ℝ} (hc:IsCompact K):
    Set.Finite {t|t∈K ∧ height S c t=0}:=
  analytic_coincidences (height_analytic S c) analyticOnNhd_const h hc
attribute [local instance] Classical.propDecidable
def contacts (S:Level) (q:Request):Finset ℝ:=
  if h:contained S q.1 then ∅ else (contact_finite S q.1 h (compact_region q)).toFinset
theorem is_contact {S:Level} {q:Request} (h:¬contained S q.1) {t:ℝ}:
    t∈contacts S q ↔ t∈region q ∧ height S q.1 t=0:=by
  simp only [contacts,dif_neg h,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
theorem cell_sign {S:Level} {c:AnalyticCurve} {a b x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b)
    (clear:∀z∈Ioo a b,height S c z≠0):0<height S c x ↔ 0<height S c y:=by
  have f:Continuous (height S c):=continuousOn_univ.mp (height_analytic S c).continuousOn
  have one {x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b) (pos:0<height S c x):0<height S c y:=by
    by_contra! neg
    obtain ⟨v,hv,z⟩:=isPreconnected_Ioo.intermediate_value hy hx f.continuousOn (show (0:ℝ)∈Icc (height S c y) (height S c x) from ⟨neg,pos.le⟩)
    exact clear v hv z
  exact ⟨one hx hy,one hy hx⟩
def plusLeft (S:Level) (c:AnalyticCurve) (u:ℝ):Prop:=∀ᶠ t in 𝓝[<] u,0<height S c t
def plusRight (S:Level) (c:AnalyticCurve) (u:ℝ):Prop:=∀ᶠ t in 𝓝[>] u,0<height S c t
theorem germ_right {S:Level} {c:AnalyticCurve} {a b m:ℝ} (hm:m∈Ioo a b)
    (clear:∀z∈Ioo a b,height S c z≠0):plusRight S c a ↔ 0<height S c m:=by
  constructor
  · intro h;obtain ⟨z,hz,pos⟩:=(Filter.Eventually.and (Ioo_mem_nhdsGT (hm.1.trans hm.2)) h).exists
    exact (cell_sign hz hm clear).mp pos
  · intro h;exact Filter.mem_of_superset (Ioo_mem_nhdsGT (hm.1.trans hm.2)) (fun _ hz=>(cell_sign hm hz clear).mp h)
theorem germ_left {S:Level} {c:AnalyticCurve} {a b m:ℝ} (hm:m∈Ioo a b)
    (clear:∀z∈Ioo a b,height S c z≠0):plusLeft S c b ↔ 0<height S c m:=by
  constructor
  · intro h;obtain ⟨z,hz,pos⟩:=(Filter.Eventually.and (Ioo_mem_nhdsLT (hm.1.trans hm.2)) h).exists
    exact (cell_sign hz hm clear).mp pos
  · intro h;exact Filter.mem_of_superset (Ioo_mem_nhdsLT (hm.1.trans hm.2)) (fun _ hz=>(cell_sign hm hz clear).mp h)
#print axioms contact_finite
#print axioms germ_left
#print axioms germ_right
end LQG.Kinematics.Graph.Curved
