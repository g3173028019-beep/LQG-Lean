import LQG.Canonical.ADMCurvedTangentConnection
/-! Canonical H-H computed by building each metric tangent and its
first/second spatial derivatives from the supplied fields. No
Hamiltonian vector field or external family derivation is required.
An independent agreement theorem recovers the usual derivative
whenever the fields do arise from a differentiable family. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def scalarTangent (D:Derivs R)(m:MetricData R)(p h:Mat R):R:=
  kineticQResponse m.ρ m.inv m.half m.q m.u p h -
  (pair (densityResponse m.ρ m.half m.u h) (coordRicci D (conn D m))+
   pair (sm m.ρ m.u) (linearRicci D (conn D m) (tangentConn D m h)))

theorem scale_one (a:Mat R):sm 1 a=a :=by funext i j;unfold sm;grind
theorem scale_density_response (ρ half l:R)(u h:Mat R):
    densityResponse ρ half u (sm l h)=sm l (densityResponse ρ half u h) :=by
  simp only [densityResponse,volumeResponse,invResponse,sm_right,sm_left,tr_sm]
  funext i j;unfold matPlus sm;grind
theorem scale_kinetic_response (ρ inv half l:R)(q u p h:Mat R):
    kineticQResponse ρ inv half q u p (sm l h)=l*kineticQResponse ρ inv half q u p h :=by
  simp only [kineticQResponse,recipResponse,volumeResponse,sm_right,tr_sm];grind

/-- Agreement of the jet construction with differentiation of the full
nonlinear Hamiltonian along any commuting smooth metric family, π fixed. -/
theorem tangent_is_derivative (D:Derivs R)(m:MetricData R)(p:Mat R)(V:Variation D)
    (pfixed:entryD (varDer V) p=zeroMat):
    V.v (scalarDensity D m p)=scalarTangent D m p (entryD (varDer V) m.q) := by
  let A:=varDer V
  let h:=entryD A m.q
  have eh:entryD A m.q=sm 1 h:=(scale_one h).symm
  have dk:=kinetic_response A m.q m.u p h m.qu m.ρ m.inv m.half 1 m.vol m.unit m.halves eh pfixed
  have dw:=density_response A m.q m.u h m.qu m.uq m.ρ m.inv m.half 1 m.vol m.unit m.halves eh
  rw [scale_one] at dw
  have dp:=derivative_pair A (sm m.ρ m.u) (coordRicci D (conn D m))
  rw [dw] at dp
  have dr:entryD A (coordRicci D (conn D m))=linearRicci D (conn D m) (tangentConn D m h):=by
    funext i j
    change V.v (coordRicci D (conn D m) i j)=_
    rw [ricci_first_variation]
    simp only [literal_conn_derivative]
    rfl
  rw [dr] at dp
  change V.v (kinetic m.inv m.half m.q p)=_ at dk
  change V.v (potential D m)=_ at dp
  change V.v (kinetic m.inv m.half m.q p-potential D m)=_
  rw [V.sub,dk,dp];change 1*_-_=kineticQResponse _ _ _ _ _ _ h-_
  grind

theorem velocity_symmetric (m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)(i j:Ix):
    velocity m p i j=velocity m p j i :=by
  simp only [velocity,metricChange,deWitt,sub,prod,sm,tr,three,ps,m.qs];grind

/-- The only terms involving derivatives of the smearing in the exact
first variation are the computed Ricci-variation boundary divergence. -/
theorem tangent_lapse (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)(s:R):
    scalarTangent D m p (sm s (velocity m p))=s*metricUltralocal D m p-
      ordinaryDiv D (sourceFlux D (conn D m) p s) :=by
  let g:=conn D m
  let h:=sm s (velocity m p)
  have hs:∀i j,h i j=h j i:=by intro i j;unfold h sm;rw [velocity_symmetric m p ps i j]
  have ws:∀i j,(sm m.ρ m.u) i j=(sm m.ρ m.u) j i:=by intro i j;unfold sm;rw [m.us i j]
  have gs:=levi_torsion D m.q m.u m.half m.qs
  have hq:=levi_lower_compatible D m.q m.u m.qu m.qs m.half m.halves
  have dw:=density_compatible_of_lower D m.q m.u g m.qu m.uq hq m.ρ m.inv m.half m.vol m.unit m.halves
  have e:=contracted_ricci_divergence D g (tangentConn D m h) (sm m.ρ m.u) gs
    (tangent_torsion D m h hs) ws dw
  have ec:=tangent_current D m h hs
  have vv:m.ρ*m.inv=1:=by have a:=m.unit;grind
  change divMomentum D g (traceRaised m.ρ m.u (sm s (metricChange m.inv m.q p)))=_ at ec
  rw [weighted_source s m.ρ m.inv vv m.q m.u p m.uq m.qu] at ec
  have src:divMomentum D g (sm s (sm 2 p))=sourceFlux D g p s :=
    funext (source_is_flux D g gs p s fun i=>d_two (spatialDer D i))
  rw [src] at ec;rw [←ec] at e
  unfold scalarTangent
  rw [scale_kinetic_response,scale_density_response,pair_sm s]
  change s*_-(_+pair (sm m.ρ m.u) (linearRicci D g (tangentConn D m h)))=_
  rw [e];unfold metricUltralocal;grind

def canonicalJet (D:Derivs R)(m:MetricData R)(p:Mat R)(n s:R):R:=
  n*scalarTangent D m p (sm s (velocity m p))-
    s*scalarTangent D m p (sm n (velocity m p))

/-- No abstract field-variation inputs besides the two lapse functions:
both the metric derivative and the genuine two-derivative curvature
response in the canonical bracket are now explicitly constructed. -/
theorem curved_HH_jet (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)(n s:R):
    canonicalJet D m p n s=
      shiftDensity D m p (shiftVector m.u (beta D n s))+
      ordinaryDiv D (fun i=> -2*flux p (beta D n s) i) := by
  have e:=raw_current D (conn D m) p ps n s
  rw [boundary_explicit D (conn D m) p ps n s] at e
  rw [canonicalJet,tangent_lapse D m p ps s,tangent_lapse D m p ps n,shift_pairing]
  grind

#print axioms tangent_is_derivative
#print axioms curved_HH_jet
end LQG.Canonical.CurvedADM
