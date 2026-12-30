import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/-! Strong, not norm, limits of bounded functions of the nearby
area operators. The exact finite-graph eventual identity is
extended to *all* vectors, with no countability assumption on the
full AL Hilbert space. Ordinary pinned Mathlib target. -/
open Set Filter
open scoped Topology
namespace LQG.Kinematics.RealCollar
variable {H:Type*}[NormedAddCommGroup H][NormedSpace ℂ H]
 {ι:Type*}(l:Filter ι)
theorem strong_limit (T:ι→H→L[ℂ]H)(B:H→L[ℂ]H)(s:Set H)(hd:Dense s)
 (ht:∀i,‖T i‖≤1)(hb:‖B‖≤1)(exactCore:∀x∈s,∀ᶠ i in l,T i x=B x):
 ∀x:H,Tendsto (fun i=>T i x) l (𝓝 (B x)):=by
 intro x;apply Metric.tendsto_nhds.mpr;intro ε hε
 obtain ⟨y,sy,close⟩:=hd.exists_dist_lt x (show 0<ε/2 by linarith)
 filter_upwards [exactCore y sy] with i eq
 have u:dist (T i x) (T i y) ≤ dist x y:=by
  calc _ ≤ ‖T i‖*dist x y:=(T i).dist_le_opNorm _ _
       _ ≤ 1*dist x y:=mul_le_mul_of_nonneg_right (ht i) dist_nonneg
       _ = _ :=one_mul _
 have v:dist (B y) (B x) ≤ dist x y:=by
  calc _ ≤ ‖B‖*dist y x:=B.dist_le_opNorm _ _
       _ ≤ 1*dist y x:=mul_le_mul_of_nonneg_right hb dist_nonneg
       _ = _ :=by rw [one_mul,dist_comm]
 have z:=dist_triangle (T i x) (T i y) (B x)
 rw [eq] at z u
 linarith
end LQG.Kinematics.RealCollar
