import LQG.Canonical.ADMCurvedShiftGenerator
/-! Off-shell mixed constraint bracket. The independent charge D[X]
generates the two Lie directions; we differentiate the full ADM scalar
density in them, retaining the ordinary boundary divergence. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def scalarBoth (D:Derivs R)(m:MetricData R)(p h z:Mat R):R:=
  scalarTangent D m p h+tr (prod z (velocity m p))

theorem actual_both_response (D:Derivs R)(m:MetricData R)(p:Mat R)(V:Variation D):
    V.v (scalarDensity D m p)=scalarBoth D m p (entryD (varDer V) m.q) (entryD (varDer V) p) :=by
  let A:=varDer V
  let h:=entryD A m.q;let z:=entryD A p
  have d:=kinetic_both_derivative m p A
  change V.v (kinetic m.inv m.half m.q p)=kineticBoth m p h z at d
  rw [kinetic_both_direction] at d
  have w:=density_response A m.q m.u h m.qu m.uq m.ρ m.inv m.half 1 m.vol m.unit m.halves (scale_one h).symm
  rw [scale_one] at w
  have v:=derivative_pair A (sm m.ρ m.u) (coordRicci D (conn D m))
  have c:entryD A (coordRicci D (conn D m))=linearRicci D (conn D m) (tangentConn D m h):=by
    funext i j;change V.v (coordRicci D (conn D m) i j)=_
    rw [ricci_first_variation];simp only [literal_conn_derivative];rfl
  rw [w,c] at v;change V.v (potential D m)=_ at v
  change V.v (kinetic m.inv m.half m.q p-potential D m)=_
  rw [V.sub,d,v]
  change _=(kineticQResponse _ _ _ _ _ _ h-(_+_))+tr (prod z (velocity m p))
  grind

theorem lie_scalar_density (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)(x:Vec R):
    scalarBoth D m p (lieLower D x m.q) (liePi D x p)=
      transportX D x (scalarDensity D m p)+tr (jacobian D x)*scalarDensity D m p :=by
  have k:=lie_kinetic_density D m p x
  rw [kinetic_both_direction] at k
  have c:=lie_curvature_density D dc m x
  simp only [scalarBoth,scalarTangent,scalarDensity,adv_sub]
  grind

/-- Conventional sign: {D[X],H[N]} is H[X(N)] after the exact
divergence is dropped; {H[N],D[X]} has the opposite sign. -/
def mixedCanonical (D:Derivs R)(m:MetricData R)(p:Mat R)(x:Vec R)(n:R):R:=
  -n*scalarBoth D m p (lieLower D x m.q) (liePi D x p)

theorem curved_DH_local (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)
    (x:Vec R)(n:R):
    mixedCanonical D m p x n=transportX D x n*scalarDensity D m p-
      ordinaryDiv D (fun i=>x i*(n*scalarDensity D m p)) :=by
  rw [mixedCanonical,lie_scalar_density D dc,transport_density_flux,adv_mul];grind

#print axioms actual_both_response
#print axioms curved_DH_local
end LQG.Canonical.CurvedADM
