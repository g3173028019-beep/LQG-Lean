import LQG.Canonical.ADMCurvedKinetic
/-! Classical off-shell H-H on arbitrary smooth chart data represented
in a spatial differential ring. We build curvature from the actual
Levi-Civita connection, use the momentum derivative of the actual
DeWitt kinetic term, and vary the full Hamiltonian density. The
result is the diffeomorphism constraint PLUS an explicit ordinary
boundary term. The final integrated theorem states its precise Stokes
hypothesis and does not presuppose vanishing of this Poisson bracket. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

structure MetricData (R:Type) [CommRing R] where
  q:Mat R
  u:Mat R
  ρ:R
  inv:R
  half:R
  qs:∀i j,q i j=q j i
  us:∀i j,u i j=u j i
  qu:prod q u=Id
  uq:prod u q=Id
  vol:ρ*ρ=detMetric q
  unit:inv*ρ=1
  halves:half+half=1

def conn (D:Derivs R)(m:MetricData R):Gamma R:=leviCivita D m.q m.u m.half
def potential (D:Derivs R)(m:MetricData R):R:=pair (sm m.ρ m.u) (coordRicci D (conn D m))
def scalarDensity (D:Derivs R)(m:MetricData R)(p:Mat R):R:=kinetic m.inv m.half m.q p-potential D m
def velocity (m:MetricData R)(p:Mat R):Mat R:=metricChange m.inv m.q p

theorem derivative_pair (A:AlgDer R)(a b:Mat R):
    A.d (pair a b)=pair (entryD A a) b+pair a (entryD A b) :=by
  simp only [pair,d_three,A.mul,entryD,three_add]
theorem pair_sm (x:R)(a b:Mat R):pair (sm x a) b=x*pair a b :=by
  simp only [pair,sm,three];grind

def metricUltralocal (D:Derivs R)(m:MetricData R)(p:Mat R):R:=
  let v:=velocity m p
  kineticQResponse m.ρ m.inv m.half m.q m.u p v-
    pair (densityResponse m.ρ m.half m.u v) (coordRicci D (conn D m))

/-- At fixed π the direction δq=m ∂K/∂π is selected by the
momentum derivative theorem. Derivatives of this direction are not
frozen: they occur in the full varied Ricci tensor. -/
def metricLeg (D:Derivs R)(m:MetricData R)(p:Mat R)(lapse:R)(V:Variation D):Prop:=
  entryD (varDer V) m.q=sm lapse (velocity m p) ∧ entryD (varDer V) p=zeroMat

theorem directional_scalar (D:Derivs R)(m:MetricData R)(p:Mat R)(s:R)(V:Variation D)
    (leg:metricLeg D m p s V):
    V.v (scalarDensity D m p)=s*metricUltralocal D m p-
      ordinaryDiv D (sourceFlux D (conn D m) p s) := by
  obtain ⟨vary,pfixed⟩:=leg
  let g:=conn D m
  have gs:=levi_torsion D m.q m.u m.half m.qs
  have hq:=levi_lower_compatible D m.q m.u m.qu m.qs m.half m.halves
  have dw:=density_compatible_of_lower D m.q m.u g m.qu m.uq hq m.ρ m.inv m.half m.vol m.unit m.halves
  have du:=inverse_compatible_of_lower D m.q m.u g m.qu m.uq hq
  have ws:∀i j,(sm m.ρ m.u) i j=(sm m.ρ m.u) j i:=by intro i j;unfold sm;rw [m.us i j]
  have pal:=metric_density_palatini D V g (sm m.ρ m.u) gs ws dw
  have ec:=varied_metric_current D g m.q m.u m.ρ V gs m.qs m.us m.uq hq dw du
  change divMomentum D g (traceRaised m.ρ m.u (entryD (varDer V) m.q))=_ at ec
  have vv:m.ρ*m.inv=1:=by have h:=m.unit;grind
  rw [vary,velocity,weighted_source s m.ρ m.inv vv m.q m.u p m.uq m.qu] at ec
  have two:∀i,D.d i 2=0:=fun i=>d_two (spatialDer D i)
  have src:divMomentum D g (sm s (sm 2 p))=sourceFlux D g p s :=
    funext (source_is_flux D g gs p s two)
  rw [src] at ec;rw [←ec] at pal
  have dk:=kinetic_response (varDer V) m.q m.u p (velocity m p) m.qu
    m.ρ m.inv m.half s m.vol m.unit m.halves vary pfixed
  have dr:=density_response (varDer V) m.q m.u (velocity m p) m.qu m.uq
    m.ρ m.inv m.half s m.vol m.unit m.halves vary
  have ep:=derivative_pair (varDer V) (sm m.ρ m.u) (coordRicci D g)
  rw [dr,pair_sm s] at ep
  change V.v (potential D m)=s*pair _ (coordRicci D g)+pair _ (fun i j=>V.v (coordRicci D g i j)) at ep
  rw [pal] at ep
  change V.v (kinetic m.inv m.half m.q p)=_ at dk
  change V.v (kinetic m.inv m.half m.q p-potential D m)=_
  rw [V.sub,dk,ep];unfold metricUltralocal
  change _=s*(_-pair _ (coordRicci D g))-ordinaryDiv D (sourceFlux D g p s)
  grind

def shiftVector (u:Mat R)(v:Vec R)(i:Ix):R:=three fun j=>u i j*v j
def momentumCovector (D:Derivs R)(g:Gamma R)(q p:Mat R)(i:Ix):R:=
  -2*three (fun j=>q i j*divMomentum D g p j)
def shiftDensity (D:Derivs R)(m:MetricData R)(p:Mat R)(x:Vec R):R:=
  three (fun i=> x i*momentumCovector D (conn D m) m.q p i)

/-- The vector that smears the genuine covector constraint is q⁻¹β;
this metric dependence of the structure function is retained. -/
theorem shift_pairing (D:Derivs R)(m:MetricData R)(p:Mat R)(b:Vec R):
    shiftDensity D m p (shiftVector m.u b)=
      -2*three (fun i=>b i*divMomentum D (conn D m) p i) := by
  calc
    _ = -2*three (fun j=>b j*three (fun k=>divMomentum D (conn D m) p k*
           prod m.u m.q j k)) := by
      simp only [shiftDensity,shiftVector,momentumCovector,prod,three,m.us];grind
    _ = _ :=by rw [m.uq];simp only [sum_mul_delta]

def rawCanonical (D:Derivs R)(m:MetricData R)(p:Mat R)(n s:R)(Vn Vs:Variation D):R:=
  n*Vs.v (scalarDensity D m p)-s*Vn.v (scalarDensity D m p)

/-- Direct differential-algebra first variations of the full Hamiltonian
give exactly the momentum constraint smeared with the structure
function, plus the stated current. Equality is not merely on-shell. -/
theorem curved_HH_local (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (n s:R)(Vn Vs:Variation D)(hn:metricLeg D m p n Vn)(hs:metricLeg D m p s Vs):
    rawCanonical D m p n s Vn Vs=
      shiftDensity D m p (shiftVector m.u (beta D n s))+
      ordinaryDiv D (fun i=> -2*flux p (beta D n s) i) := by
  have e:=raw_current D (conn D m) p ps n s
  rw [boundary_explicit D (conn D m) p ps n s] at e
  rw [rawCanonical,directional_scalar D m p s Vs hs,directional_scalar D m p n Vn hn,shift_pairing]
  grind

/-- On a closed slice (or on the compactly supported domain), the
global input is Stokes for exact coordinate divergences. No global
chart, existence of a metric for all parameters, functional smoothness,
or quantization conclusion is supplied by the algebraic proof. -/
theorem curved_HH_smeared {S:Type} [CommRing S] (I:R→S)
    (add:∀a b,I (a+b)=I a+I b)(D:Derivs R)(m:MetricData R)(p:Mat R)
    (ps:∀i j,p i j=p j i)(n s:R)(Vn Vs:Variation D)
    (hn:metricLeg D m p n Vn)(hs:metricLeg D m p s Vs)
    (stokes:I (ordinaryDiv D (fun i=> -2*flux p (beta D n s) i))=0):
    I (rawCanonical D m p n s Vn Vs)=I (shiftDensity D m p (shiftVector m.u (beta D n s))) := by
  rw [curved_HH_local D m p ps n s Vn Vs hn hs,add,stokes];grind

#print axioms directional_scalar
#print axioms curved_HH_local
#print axioms curved_HH_smeared
end LQG.Canonical.CurvedADM
