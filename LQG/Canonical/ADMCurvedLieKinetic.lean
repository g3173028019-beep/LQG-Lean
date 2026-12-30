import LQG.Canonical.ADMCurvedLieDensity
/-! The weight of the kinetic Hamiltonian under a spatial diffeomorphism
is obtained by varying both canonical tensors. The trace of the
commutator of the local Jacobian with πq vanishes in both invariants;
the surviving weight is exactly +1, not twice the momentum weight. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def mixedVelocity (q p h z:Mat R):Mat R:=matPlus (prod z q) (prod p h)
def kineticBoth (m:MetricData R)(p h z:Mat R):R:=
  let b:=prod p m.q
  let t:=mixedVelocity m.q p h z
  recipResponse m.ρ m.inv m.half m.u h*(tr (prod b b)-m.half*(tr b*tr b))+
    m.inv*(2*tr (prod b t)-m.half*(tr t*tr b+tr b*tr t))

theorem kinetic_both_direction (m:MetricData R)(p h z:Mat R):
    kineticBoth m p h z=kineticQResponse m.ρ m.inv m.half m.q m.u p h+
      tr (prod z (velocity m p)) := by
  simp only [kineticBoth,kineticQResponse,mixedVelocity,left_distrib_matrix,trace_plus,
    velocity,metricChange,deWitt,sm_right,sub_right,tr_sm,tr_sub]
  rw [cyclic (prod p m.q) (prod z m.q),assoc z m.q (prod p m.q)]
  have h':=congrArg (fun t:R=>t*(m.inv*tr (prod p m.q)*tr (prod z m.q))) m.halves
  grind

theorem mixed_add (q p a b c d:Mat R):
    mixedVelocity q p (matPlus a b) (matPlus c d)=
      matPlus (mixedVelocity q p a c) (mixedVelocity q p b d) :=by
  simp only [mixedVelocity,right_distrib_matrix,left_distrib_matrix]
  funext i j;unfold matPlus;grind

theorem kinetic_both_add (m:MetricData R)(p h a z b:Mat R):
    kineticBoth m p (matPlus h a) (matPlus z b)=kineticBoth m p h z+kineticBoth m p a b:=by
  simp only [kineticBoth,mixed_add,left_distrib_matrix,trace_plus,recipResponse,plus_volume_response];grind

theorem kinetic_both_derivative (m:MetricData R)(p:Mat R)(A:AlgDer R):
    A.d (kinetic m.inv m.half m.q p)=kineticBoth m p (entryD A m.q) (entryD A p) :=by
  have r:=reciprocal_response A m.q m.u (entryD A m.q) m.qu m.ρ m.inv m.half 1
    m.vol m.unit m.halves (scale_one _).symm
  simp only [kinetic,kineticBoth,A.mul,A.sub,d_half A _ m.halves,r,derivative_square_trace]
  simp only [derivative_trace,matrix_derivative_product,mixedVelocity];grind

def mixedFrame (j b:Mat R):Mat R:=matPlus (sub (sm (tr j) b) (prod j b)) (prod b j)
theorem mixed_frame_derivative (m:MetricData R)(p j:Mat R):
    mixedVelocity m.q p (lowerFrame j m.q) (upperDensityFrame j p)=mixedFrame j (prod p m.q) :=by
  simp only [mixedVelocity,lowerFrame,upperDensityFrame,mixedFrame,sub_left,right_distrib_matrix,
    left_distrib_matrix,sm_left,assoc]
  funext i k;unfold sm matPlus sub;grind

theorem frame_trace (j b:Mat R):tr (mixedFrame j b)=tr j*tr b :=by
  rw [mixedFrame,trace_plus,tr_sub,tr_sm,cyclic j b];grind
theorem frame_double_trace (j b:Mat R):tr (prod b (mixedFrame j b))=tr j*tr (prod b b) :=by
  rw [mixedFrame,left_distrib_matrix,sub_right,sm_right,trace_plus,tr_sub,tr_sm,
    cyclic b (prod b j),assoc b j b];grind

theorem kinetic_both_frame (m:MetricData R)(p j:Mat R):
    kineticBoth m p (lowerFrame j m.q) (upperDensityFrame j p)=tr j*kinetic m.inv m.half m.q p :=by
  simp only [kineticBoth,mixed_frame_derivative,frame_recip,frame_trace,frame_double_trace,kinetic];grind

theorem lie_kinetic_density (D:Derivs R)(m:MetricData R)(p:Mat R)(x:Vec R):
    kineticBoth m p (lieLower D x m.q) (liePi D x p)=
      transportX D x (kinetic m.inv m.half m.q p)+tr (jacobian D x)*kinetic m.inv m.half m.q p :=by
  rw [lie_lower_matrix,liePi,kinetic_both_add,kinetic_both_frame,←kinetic_both_derivative];rfl

#print axioms kinetic_both_direction
#print axioms lie_kinetic_density
end LQG.Canonical.CurvedADM
