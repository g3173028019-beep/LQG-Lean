import LQG.Canonical.ADMCurvedLieRicci
/-! Prove that the connection Lie law used in the Ricci transformation
really is the tangent of the metric Levi-Civita connection, not a
separate transformation rule imposed by definition. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

theorem recover_conn_lower (m:MetricData R)(c:Gamma R)(cs:∀k i j,c k i j=c k j i)
    (k i j:Ix):
    m.half*three (fun a=>m.u k a*(metricLowerRHS m.q c i a j+
      metricLowerRHS m.q c j a i-metricLowerRHS m.q c a i j))=c k i j :=by
  calc
    _ = (m.half+m.half)*three (fun b=>c b i j*prod m.u m.q k b) :=by
      simp only [metricLowerRHS,prod,three,cs,m.qs];grind
    _ = _ :=by rw [m.uq,sum_mul_delta,m.halves];grind

theorem lower_conn_unique (m:MetricData R)(a b:Gamma R)
    (asym:∀k i j,a k i j=a k j i)(bsym:∀k i j,b k i j=b k j i)
    (h:∀k i j,metricLowerRHS m.q a k i j=metricLowerRHS m.q b k i j):
    a=b :=by
  funext k i j
  rw [←recover_conn_lower m a asym k i j,←recover_conn_lower m b bsym k i j]
  simp only [h]

theorem lie_lower_sym (D:Derivs R)(x:Vec R)(q:Mat R)(qs:∀i j,q i j=q j i)(i j:Ix):
    lieLower D x q i j=lieLower D x q j i :=by simp only [lieLower,three,qs];grind

set_option maxHeartbeats 2200000 in
theorem lie_preserves_compatibility (D:Derivs R)(dc:commuteSpace D)
    (x:Vec R)(g:Gamma R)(q:Mat R)(gs:∀k i j,g k i j=g k j i)
    (qs:∀i j,q i j=q j i)(hq:lowerCompatible D g q)(k i j:Ix):
    lowerCovariant D g (lieLower D x q) k i j=
    metricLowerRHS q (lieConnection D x g) k i j :=by
  unfold lowerCompatible at hq
  simp only [lowerCovariant,lieLower,metricLowerRHS,lieConnection,
    three_d,D.add,D.mul,derivative_adv D dc,hq,adv_three,adv_add,adv_mul]
  unfold commuteSpace at dc
  simp only [three,gs,qs,dc];grind

/-- The lie connection law is forced by actual metric compatibility
and torsionlessness, including the mixed second derivative of X. -/
theorem lie_tangent_connection (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(x:Vec R):
    tangentConn D m (lieLower D x m.q)=lieConnection D x (conn D m) :=by
  have gs:=levi_torsion D m.q m.u m.half m.qs
  have hq:=levi_lower_compatible D m.q m.u m.qu m.qs m.half m.halves
  have hs:=lie_lower_sym D x m.q m.qs
  apply lower_conn_unique m _ _ (tangent_torsion D m _ hs) (lie_conn_symmetric D dc x _ gs)
  intro k i j
  rw [←tangent_lower_compatibility D m _ hs]
  exact lie_preserves_compatibility D dc x _ _ gs m.qs hq k i j

theorem metric_lie_ricci (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(x:Vec R):
    linearRicci D (conn D m) (tangentConn D m (lieLower D x m.q)) =
      lieLower D x (coordRicci D (conn D m)) :=by
  rw [lie_tangent_connection D dc m x]
  exact funext (fun i=>funext (ricci_lie_transformation D dc x _ (levi_torsion D m.q m.u m.half m.qs) i))

#print axioms metric_lie_ricci
end LQG.Canonical.CurvedADM
