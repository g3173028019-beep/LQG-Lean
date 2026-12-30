import LQG.SpinFoam.PauliCovector

/-! Exact directional derivative of one coherent wedge along two arbitrary
traceless frame tangents and a shared moving spinor. Projective stationarity
cancels the spinor velocity; the remaining terms are precisely the two
outward Pauli covectors. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix
open scoped Matrix BigOperators Topology
noncomputable section
def nodeLie(X:Frame)(V:Mat2):Mat2:=conjugate (adjFrame X) V
def groupComp(X:Frame)(V:Mat2):Fin 3→ℂ:=pauliCoeff (nodeLie X V)
theorem matrix_acts(U V:Mat2)(z:Spinor):act (U*V) z=act U (act V z):=by apply Prod.ext <;>simp [act,Matrix.mul_apply,Fin.sum_univ_two]<;>ring
theorem node_translated(X:Frame)(V:Mat2)(z:Spinor):act (X.valᴴ*V) z=act (nodeLie X V) (transport X z):=by
  let C:=adjFrame X
  have id:C⁻¹.val*C.val=(1:Mat2):=by change (C⁻¹*C).val=_;simp
  change act (C.val*V) z=act (conjugate C V) (act C.val z)
  rw [←matrix_acts,conjugate,Matrix.mul_assoc (C.val*V),id,Matrix.mul_one]
def movingEnd(X:Frame)(V:Mat2)(z:ℝ→Spinor)(t:ℝ):Spinor:=act (commonMatrix X V t) (z t)
theorem moving_zero(X:Frame)(V:Mat2)(z:ℝ→Spinor):movingEnd X V z 0=transport X (z 0):=by rw [movingEnd,common_origin,adj_action]
def endVelocity(X:Frame)(V:Mat2)(a w:Spinor):Spinor:=act (nodeLie X V) (transport X a)+transport X w
theorem moving_slope(X:Frame)(V:Mat2)(tr:V.trace=0){z:ℝ→Spinor}{w:Spinor}(dz:HasDerivAt z w 0):
    HasDerivAt (movingEnd X V z) (endVelocity X V (z 0) w) 0:=by
  simpa only [movingEnd,endVelocity,common_origin,adj_action,node_translated] using! act_jet (common_tangent X V tr) dz
theorem relative_orbit_slope(X Y:Frame)(V W:Mat2)(v:V.trace=0)(w:W.trace=0)
    {ξ η z q:Spinor}(hξ:sizeSq ξ=1)(hη:sizeSq η=1)
    (source:∃c,ξ=scale c (transport X z))(sink:∃c,antipode η=scale c (transport Y z))
    (spin:tangentGap X Y z q=0):
    covSlope (transport Y z) (endVelocity Y W z q)-covSlope (transport X z) (endVelocity X V z q)=
    -(readBoundary (groupComp X V) ξ+readBoundary (groupComp Y W) η):=by
  have va: (nodeLie X V).trace=0:=(conjugate_trace (adjFrame X) V).trans v
  have wb: (nodeLie Y W).trace=0:=(conjugate_trace (adjFrame Y) W).trans w
  have L:=cov_group hξ source (nodeLie X V) va
  have R:=cov_group ((sizeSq_antipode η).trans hη) sink (nodeLie Y W) wb
  rw [read_antipodal] at R
  unfold tangentGap at spin;have e:=sub_eq_zero.mp spin
  simp only [endVelocity,cov_add,L,R,e,groupComp];ring

set_option maxHeartbeats 450000 in
theorem native_wedge_first(n:ℕ)(p:ℝ)(X Y:Frame)(V W:Mat2)(v:V.trace=0)(w:W.trace=0)
    {ξ η:Spinor}(hξ:sizeSq ξ=1)(hη:sizeSq η=1){z:ℝ→Spinor}{q:Spinor}(dz:HasDerivAt z q 0)(nz:z 0≠(0,0))
    (source:∃c,ξ=scale c (transport X (z 0)))(sink:∃c,antipode η=scale c (transport Y (z 0)))
    (spin:tangentGap X Y (z 0) q=0):
    let k:=fun t=>coherentKernel (n+1) p (movingEnd X V z t) (movingEnd Y W z t) ξ η
    HasDerivAt k (k 0 * (I*(spinPhaseSlope (n+1) p (-(readBoundary (groupComp X V) ξ+readBoundary (groupComp Y W) η)):ℝ))) 0:=by
  dsimp only
  have a:=moving_slope X V v dz;have b:=moving_slope Y W w dz
  have aa:movingEnd X V z 0≠(0,0):=by rw [moving_zero];exact transport_ne_zero _ nz
  have bb:movingEnd Y W z 0≠(0,0):=by rw [moving_zero];exact transport_ne_zero _ nz
  have xx:∃c,ξ=scale c (movingEnd X V z 0):=by rwa [moving_zero]
  have yy:∃c,antipode η=scale c (movingEnd Y W z 0):=by rwa [moving_zero]
  have d:=actual_wedge_orbit_deriv n p ξ η (A:=movingEnd X V z) (B:=movingEnd Y W z) (α:=endVelocity X V (z 0) q) (β:=endVelocity Y W (z 0) q) a b aa bb xx yy
  have gap:covSlope (movingEnd Y W z 0) (endVelocity Y W (z 0) q)-covSlope (movingEnd X V z 0) (endVelocity X V (z 0) q)=
      -(readBoundary (groupComp X V) ξ+readBoundary (groupComp Y W) η):=by
    rw [moving_zero,moving_zero];exact relative_orbit_slope X Y V W v w hξ hη source sink spin
  rw [gap] at d;exact d
#print axioms native_wedge_first
end
end LQG.SpinFoam.GroupHessian
