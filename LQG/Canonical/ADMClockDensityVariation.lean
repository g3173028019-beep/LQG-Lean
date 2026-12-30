import LQG.Canonical.ADMClockGravitySymbol
/-! Verify that the three coefficient functions inserted in the curved
canonical symbol are precisely the field-space derivative of the
composite density ρ K(C/ρ, qⁱʲCᵢCⱼ/ρ²). In particular the explicit
metric response is not replaced by frozen metric or lapse data. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def entryV (A:AlgDer R)(l:Vec R):Vec R:=fun i=>A.d (l i)
def normMomentum (m:MetricData R)(l:Vec R):R:=dotV l (shiftVector m.u l)

theorem base_momentum_derivative (A:AlgDer R)(m:MetricData R)(l:Vec R):
    A.d (normMomentum m l)=
      2*dotV (shiftVector m.u l) (entryV A l)-
      pair (outer (shiftVector m.u l) (shiftVector m.u l)) (entryD A m.q) := by
  have du:=actual_inverse_derivative A m.q m.u m.qu m.uq
  have ui(i j):A.d (m.u i j)=invResponse m.u (entryD A m.q) i j:=
    congrArg (fun v:Mat R=>v i j) du
  simp only [normMomentum,dotV,shiftVector,d_three,A.mul,ui]
  simp only [invResponse,sm,prod,outer,pair,entryV,shiftVector,three,m.us];grind

theorem normalized_C_derivative (A:AlgDer R)(m:MetricData R)(C:R):
    A.d (clockC m C)=m.inv*(A.d C-A.d m.ρ*clockC m C) :=by
  simp only [clockC,A.mul,actual_inverse_volume_derivative A m.ρ m.inv m.unit];grind

theorem normalized_D_derivative (A:AlgDer R)(m:MetricData R)(l:Vec R):
    A.d (clockD m l)=m.inv*(m.inv*A.d (normMomentum m l)-2*A.d m.ρ*clockD m l) :=by
  change A.d (m.inv*m.inv*normMomentum m l)=_
  rw [A.mul,A.mul,actual_inverse_volume_derivative A m.ρ m.inv m.unit]
  change _=m.inv*(m.inv*A.d (normMomentum m l)-2*A.d m.ρ*(m.inv*m.inv*normMomentum m l))
  grind

theorem pair_sub_first (w a b:Mat R):pair (sub a b) w=pair a w-pair b w :=by
  simp only [pair,sub,three];grind

/-- K may be either regular clock root or another scalar function.
The sole rule supplied for K in this lemma is its ordinary chain rule.
The determinant/inverse, raised momentum and all three coefficients
of δC, δC_i and δq_ij are differentiated independently here. -/
theorem true_clock_gradient (A:AlgDer R)(m:MetricData R)(C:R)(l:Vec R)(K Kc Kd:R)
    (chain:A.d K=Kc*A.d (clockC m C)+Kd*A.d (clockD m l)):
    A.d (m.ρ*K)=Kc*A.d C+dotV (clockShift m l Kd) (entryV A l)+
      pair (clockMetricCoeff m C l K Kc Kd) (entryD A m.q) :=by
  let h:=entryD A m.q
  let v:=shiftVector m.u l
  let dv:=dotV v (entryV A l)
  let pv:=pair (outer v v) h
  let c:=clockC m C;let d:=clockD m l
  let t:=K-c*Kc-2*d*Kd
  have e:=actual_volume_derivative A m.q m.u m.qu m.ρ m.inv m.half m.vol m.unit m.halves
  rw [trace_to_pair m.u _ m.us] at e
  rw [normalized_C_derivative,normalized_D_derivative,base_momentum_derivative] at chain
  change A.d K=Kc*(m.inv*(A.d C-A.d m.ρ*c))+Kd*(m.inv*(m.inv*(2*dv-pv)-2*A.d m.ρ*d)) at chain
  have factor:A.d K=m.inv*(Kc*A.d C+2*Kd*m.inv*dv-Kd*m.inv*pv-A.d m.ρ*(c*Kc+2*d*Kd)) :=by rw [chain];grind
  have un:m.ρ*m.inv=1:=by have b:=m.unit;grind
  rw [A.mul,factor,←Semiring.mul_assoc m.ρ m.inv,un]
  simp only [clockShift,dot_scaled,clockMetricCoeff,pair_sub_first,pair_sm]
  change A.d m.ρ*K+1*(Kc*A.d C+2*Kd*m.inv*dv-Kd*m.inv*pv-A.d m.ρ*(c*Kc+2*d*Kd))=
    Kc*A.d C+(2*Kd*m.inv)*dv+((m.half*m.ρ*t)*pair m.u h-(Kd*m.inv)*pv)
  have ev:A.d m.ρ=m.half*m.ρ*pair m.u h:=e
  rw [ev];unfold t;grind

#print axioms true_clock_gradient
end LQG.Canonical.CurvedADM
