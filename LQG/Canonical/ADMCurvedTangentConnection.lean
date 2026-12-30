import LQG.Canonical.ADMCurvedHamiltonianBracket
/-! Construct the connection tangent for *any* symmetric δq=h, without
assuming the existence of a parameter derivation on the base ring.
The formula is the ordinary derivative of the explicit Christoffels;
the equivalent covariant compatibility equation is proved directly. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def actUpper (a:Mat R)(g:Gamma R)(k i j:Ix):R:=three (fun l=>a k l*g l i j)
def tangentConn (D:Derivs R)(m:MetricData R)(h:Mat R)(k i j:Ix):R:=
  leviCivita D h m.u m.half k i j-actUpper (prod m.u h) (conn D m) k i j

theorem tangent_torsion (D:Derivs R)(m:MetricData R)(h:Mat R)(hs:∀i j,h i j=h j i)(k i j:Ix):
    tangentConn D m h k i j=tangentConn D m h k j i :=by
  have gs:=levi_torsion D m.q m.u m.half m.qs
  unfold tangentConn
  simp only [levi_torsion D h m.u m.half hs,actUpper,conn,gs]

theorem tangent_coordinate_rule (D:Derivs R)(m:MetricData R)(h:Mat R)(k i j:Ix):
    tangentConn D m h k i j=m.half*three (fun a=>
      invResponse m.u h k a*firstKind D m.q i j a +m.u k a*firstKind D h i j a) := by
  simp only [tangentConn,leviCivita,actUpper,conn,invResponse,sm,prod,three];grind

theorem literal_conn_derivative (D:Derivs R)(m:MetricData R)(V:Variation D)(k i j:Ix):
    V.v (conn D m k i j)=tangentConn D m (entryD (varDer V) m.q) k i j :=by
  rw [tangent_coordinate_rule]
  have du:=actual_inverse_derivative (varDer V) m.q m.u m.qu m.uq
  have e(x y):V.v (m.u x y)=invResponse m.u (entryD (varDer V) m.q) x y:=by
    exact congrArg (fun a:Mat R=>a x y) du
  have hh:V.v m.half=0:=d_half (varDer V) m.half m.halves
  simp only [conn,leviCivita,V.mul,variation_three,hh,e]
  have gf a:V.v (firstKind D m.q i j a)=firstKind D (entryD (varDer V) m.q) i j a:=by
    simp only [firstKind,V.sub,V.add,V.comm,entryD,varDer]
  simp only [gf];grind

theorem lower_raised_tangent (D:Derivs R)(m:MetricData R)(h:Mat R)(hs:∀i j,h i j=h j i)(k i j:Ix):
    metricLowerRHS m.q (leviCivita D h m.u m.half) k i j=D.d k (h i j) := by
  calc
    _ = m.half*(three (fun a=>firstKind D h k i a*prod m.q m.u j a)+
                 three (fun a=>firstKind D h k j a*prod m.q m.u i a)) := by
      simp only [metricLowerRHS,leviCivita,prod,three,m.qs];grind
    _ = _ :=by
      rw [m.qu,sum_mul_delta,sum_mul_delta]
      have t:=congrArg (fun s:R=>s*D.d k (h i j)) m.halves
      simp only [firstKind,hs] at t ⊢;grind

theorem lower_upper_action (m:MetricData R)(h:Mat R)(hs:∀i j,h i j=h j i)(g:Gamma R)(k i j:Ix):
    metricLowerRHS m.q (actUpper (prod m.u h) g) k i j=
      three (fun l=>g l k i*h l j+g l k j*h i l) := by
  calc
    _ = three (fun a=>g a k i*prod m.q (prod m.u h) j a+
               g a k j*prod m.q (prod m.u h) i a) := by
      simp only [metricLowerRHS,actUpper,prod,three,m.qs];grind
    _ = _ := by rw [←assoc m.q m.u h,m.qu,left_id];simp only [hs]

theorem tangent_lower_compatibility (D:Derivs R)(m:MetricData R)(h:Mat R)
    (hs:∀i j,h i j=h j i)(k i j:Ix):
    lowerCovariant D (conn D m) h k i j=metricLowerRHS m.q (tangentConn D m h) k i j := by
  have dis:metricLowerRHS m.q (tangentConn D m h) k i j=
      metricLowerRHS m.q (leviCivita D h m.u m.half) k i j-
      metricLowerRHS m.q (actUpper (prod m.u h) (conn D m)) k i j := by
    simp only [metricLowerRHS,tangentConn,three];grind
  rw [dis,lower_raised_tangent D m h hs,lower_upper_action m h hs]
  rfl

/-- Direct metric-to-connection current for arbitrary symmetric tangent
data, including any lapse-weighted canonical direction. -/
theorem tangent_current (D:Derivs R)(m:MetricData R)(h:Mat R)(hs:∀i j,h i j=h j i):
    divMomentum D (conn D m) (traceRaised m.ρ m.u h)=
      palatiniFlux (sm m.ρ m.u) (tangentConn D m h) := by
  let g:=conn D m
  have gs:=levi_torsion D m.q m.u m.half m.qs
  have hq:=levi_lower_compatible D m.q m.u m.qu m.qs m.half m.halves
  have dw:=density_compatible_of_lower D m.q m.u g m.qu m.uq hq m.ρ m.inv m.half m.vol m.unit m.halves
  have du:=inverse_compatible_of_lower D m.q m.u g m.qu m.uq hq
  rw [raise_as_tensor m.ρ m.u h m.us hs]
  funext i
  rw [trace_density_derivative D g _ m.u h gs dw du]
  simp only [g,tangent_lower_compatibility D m h hs]
  exact metric_contraction_current m.ρ m.q m.u _ m.qs m.us (tangent_torsion D m h hs) m.uq i

#print axioms literal_conn_derivative
#print axioms tangent_current
end LQG.Canonical.CurvedADM
