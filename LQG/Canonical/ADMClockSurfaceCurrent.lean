import LQG.Canonical.ADMClockRegularBranches
/-! Exhibit the complete clock boundary current. An existential
equality modulo divergence alone cannot justify integration on ℝ³:
the actual primitive must be compact when the lapse tests are compact.
The two mixed D-H surface terms in fact cancel identically. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

theorem div_add_vec (D:Derivs R)(v w:Vec R):
    ordinaryDiv D (fun i=>v i+w i)=ordinaryDiv D v+ordinaryDiv D w :=by
  simp only [ordinaryDiv,D.add,three_add]

def compositeSurface (D:Derivs R)(m:MetricData R)(p:Mat R)(n s a:R)(w:Vec R)(i:Ix):R:=
  -2*flux p (beta D (n*a) (s*a)) i+
    shiftCurrent (asVec (dotV w (beta D n s)) w) m.q p i+
    (asVec s w) i*shiftCharge D (asVec n w) m.q p

def bulkCoefficients (D:Derivs R)(m:MetricData R)(p b:Mat R)(a:R)(w:Vec R)(n s:R):R:=
  a*a*shiftDensity D m p (shiftVector m.u (beta D n s))+
  a*dotV w (beta D n s)*scalarDensity D m p+
  dotV w (beta D n s)*shiftDensity D m p w+contactTerm D m p n s a w b

theorem composite_surface_exact (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p b:Mat R)
    (ps:∀i j,p i j=p j i)(a:R)(w:Vec R)(n s:R):
    compositeCanonical D m p b a w n s=
      bulkCoefficients D m p b a w n s+ordinaryDiv D (compositeSurface D m p n s a w) :=by
  have c:(fun i=>asVec n w i*((s*a)*scalarDensity D m p))=
         (fun i=>asVec s w i*((n*a)*scalarDensity D m p)):=by funext i;unfold asVec;grind
  have ad:=congrArg (fun z:R=>z*scalarDensity D m p) (adv_weighted D w a n s)
  have surf:ordinaryDiv D (compositeSurface D m p n s a w)=
      ordinaryDiv D (fun i=> -2*flux p (beta D (n*a) (s*a)) i)+
      ordinaryDiv D (shiftCurrent (asVec (dotV w (beta D n s)) w) m.q p)+
      ordinaryDiv D (fun i=>(asVec s w) i*shiftCharge D (asVec n w) m.q p) :=by
    change ordinaryDiv D (fun i=>(_+_)+_)=_
    rw [div_add_vec,div_add_vec]
  rw [surf,compositeCanonical,curved_HH_jet D m p ps,curved_DH_local D dc,curved_DH_local D dc,
      curved_DD_local D dc m p ps,c,lie_weighted]
  simp only [bulkCoefficients,scaledBeta,raisedScale,shiftScale]
  grind

theorem bulk_clock_coefficient (D:Derivs R)(m:MetricData R)(p:Mat R)(K a t n s:R):
    let l:=covMomentum D m p;let C:=scalarDensity D m p;let v:=shiftVector m.u l
    let w:=clockShift m l t;let b:=clockMetricCoeff m C l K a t
    bulkCoefficients D m p b a w n s=clockPDE (clockD m l) K a t*dotV v (beta D n s) :=by
  let l:=covMomentum D m p;let C:=scalarDensity D m p;let v:=shiftVector m.u l
  let w:=clockShift m l t;let b:=clockMetricCoeff m C l K a t
  let k:=2*t*m.inv;let Q:=dotV l v;let z:=dotV v (beta D n s)
  have cf:=contact_evaluated D m p n s a w b (clock_metric_sym m C l K a t)
  have ev:three (fun i=>three (fun j=>three (fun h=>b i j*m.q i h*w h*beta D n s j)))=
    k*((m.half*m.ρ*(K-clockC m C*a-2*clockD m l*t))-t*m.inv*Q)*z:=by
    calc
      _=three (fun j=>three (fun i=>b i j*(shiftVector m.q w i)*beta D n s j)):=by
        simp only [shiftVector,three];grind
      _=k*((m.half*m.ρ*(K-clockC m C*a-2*clockD m l*t))-t*m.inv*Q)*z:=by
        change three (fun j=>three (fun i=>_*(shiftVector m.q (asVec k v) i)*beta D n s j))=_
        rw [raisedScale,metric_lower_raise]
        simp only [b,clockMetricCoeff,k,v,Q,z,sub,sm,outer,asVec,dotV,shiftVector,three,m.us];grind
  rw [ev] at cf
  have sg:shiftDensity D m p (shiftVector m.u (beta D n s))=z:=metric_shift_dual m (beta D n s) l
  have sw:shiftDensity D m p w=k*Q:=by change dotV (asVec k v) l=k*dotV l v;rw [dot_scaled,dot_swap v l]
  have wz:dotV w (beta D n s)=k*z:=dot_scaled k v _
  have fac:=congrArg (fun r:R=>r*z) (symbol_factor m C Q K a t)
  change (a*a+a*k*C+k*k*Q+2*k*((m.half*m.ρ*(K-clockC m C*a-2*clockD m l*t))-t*m.inv*Q))*z=
    clockPDE (clockD m l) K a t*z at fac
  change bulkCoefficients D m p b a w n s=clockPDE (clockD m l) K a t*z
  rw [bulkCoefficients,sg,sw,wz,cf]
  change _+a*(k*z)*C+_+_=_
  grind

theorem actual_clock_current (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)
    (ps:∀i j,p i j=p j i)(K a t n s:R):
    let l:=covMomentum D m p
    clockCanonical D m p K a t n s=
      clockPDE (clockD m l) K a t*dotV (shiftVector m.u l) (beta D n s)+
       ordinaryDiv D (compositeSurface D m p n s a (clockShift m l t)) :=by
  simp only [clockCanonical,composite_surface_exact D dc m _ _ ps,bulk_clock_coefficient]

#print axioms actual_clock_current
end LQG.Canonical.CurvedADM
