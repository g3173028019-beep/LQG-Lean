import LQG.Geometry.GraphVertexFlags

/-! Concrete end-intertwiners, not just dimensions of invariant spaces,
assemble into nonzero gauge-invariant coefficients on every finite graph. -/
namespace LQG.Canonical.MagneticTensor
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry LQG.Geometry.OrientedVertex
variable {V E:Type} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
abbrev Kets:=∀v:V,LocalBasis Γ n v→ℂ
def tensorKet (w:Kets Γ n) (p:Indices n):ℂ:=∏v,w v (restrict Γ n p v)
theorem factor_action (w:Kets Γ n) (A:∀v:V,Matrix (LocalBasis Γ n v) (LocalBasis Γ n v) ℂ)
    (M:Matrix (Indices n) (Indices n) ℂ)
    (h:∀p q,M p q=∏v,A v (restrict Γ n p v) (restrict Γ n q v)):
    M*ᵥtensorKet Γ n w=tensorKet Γ n (fun v=>A v*ᵥw v):=by
  funext p
  change (∑q,M p q*(∏v,w v (restrict Γ n q v)))=∏v,∑b,A v (restrict Γ n p v) b*w v b
  rw [Fintype.prod_sum,←(splitBasis Γ n).sum_comp]
  apply sum_congr rfl;intro r _
  rw [h,prod_mul_distrib];rfl
theorem preserved (w:Kets Γ n) (h:∀v,EndFixed (labels Γ n v) (incoming Γ v) (w v)):
    tensorKet Γ n w∈magneticFixed Γ n:=by
  intro g
  refine (factor_action Γ n w (fun v=>orientNet (labels Γ n v) (incoming Γ v) (g v))
    (magneticAction Γ n g) (fun p q=>vertex_factorization_actual Γ n p q g)).trans ?_
  congr 1;funext v;exact h v (g v)
theorem nonzero (w:Kets Γ n) (h:∀v,w v≠0):tensorKet Γ n w≠0:=by
  choose r hr using fun v=>Function.ne_iff.mp (h v)
  let p:Indices n:=(splitBasis Γ n).symm r
  have eqn:restrict Γ n p=r:=(splitBasis Γ n).apply_symm_apply r
  intro hz
  have hz':(∏v,w v (restrict Γ n p v))=0:=congrFun hz p
  rw [eqn] at hz'
  exact (Finset.prod_ne_zero_iff.mpr (fun v _=>hr v)) hz'
#print axioms factor_action
#print axioms preserved
#print axioms nonzero
end
end LQG.Canonical.MagneticTensor
