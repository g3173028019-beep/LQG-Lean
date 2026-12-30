import LQG.Canonical.ADMCurvedSignature
/-! Real minimally coupled scalar: kinetic term (A/2) mom²/√q,
spatial gradient (B/2)√q qⁱʲ ∂ᵢφ∂ⱼφ, and genuine quadratic/quartic
potential √q U(φ). All couplings may be unequal; no assumption of
closure or scalar field equation is made. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def scalarPotential (a b f:R):R:=a*(f*f)+b*((f*f)*(f*f))
def potentialSlope (a b f:R):R:=2*a*f+4*b*(f*f*f)
def gradients (D:Derivs R)(f h:R):Mat R:=fun i j=>D.d i f*D.d j h
def matterDensity (D:Derivs R)(m:MetricData R)(A B a b f mom:R):R:=
  A*m.half*m.inv*(mom*mom)+B*m.half*pair (sm m.ρ m.u) (gradients D f f)+
    m.ρ*scalarPotential a b f
def phiVelocity (m:MetricData R)(A mom:R):R:=A*m.inv*mom
def matterMetricTangent (D:Derivs R)(m:MetricData R)(A B a b f mom:R)(h:Mat R):R:=
  A*m.half*recipResponse m.ρ m.inv m.half m.u h*(mom*mom)+
  B*m.half*pair (densityResponse m.ρ m.half m.u h) (gradients D f f)+
  volumeResponse m.ρ m.half m.u h*scalarPotential a b f
def matterPhiTangent (D:Derivs R)(m:MetricData R)(B a b f z:R):R:=
  B*m.half*(pair (sm m.ρ m.u) (gradients D z f)+
              pair (sm m.ρ m.u) (gradients D f z))+
  m.ρ*potentialSlope a b f*z

theorem derivative_potential (Z:AlgDer R)(a b f:R)(ha:Z.d a=0)(hb:Z.d b=0):
    Z.d (scalarPotential a b f)=potentialSlope a b f*Z.d f :=by
  simp only [scalarPotential,potentialSlope,Z.mul,Z.add,ha,hb];grind

theorem derivative_gradient (D:Derivs R)(V:Variation D)(f:R):
    entryD (varDer V) (gradients D f f)=matPlus (gradients D (V.v f) f) (gradients D f (V.v f)) :=by
  funext i j;simp only [entryD,varDer,gradients,matPlus,V.mul,V.comm]

/-- A simultaneous variation of q, φ and mom of the *original* scalar
Hamiltonian, checked before isolating its canonical contributions. -/
theorem matter_full_derivative (D:Derivs R)(m:MetricData R)(A B a b f mom:R)(V:Variation D)
    (hA:V.v A=0)(hB:V.v B=0)(ha:V.v a=0)(hb:V.v b=0):
    V.v (matterDensity D m A B a b f mom)=
      matterMetricTangent D m A B a b f mom (entryD (varDer V) m.q)+
      matterPhiTangent D m B a b f (V.v f)+phiVelocity m A mom*V.v mom :=by
  let Z:=varDer V;let h:=entryD Z m.q
  have ez:entryD Z m.q=sm 1 h:=(scale_one h).symm
  have er:=reciprocal_response Z m.q m.u h m.qu m.ρ m.inv m.half 1 m.vol m.unit m.halves ez
  have ev:=volume_response Z m.q m.u h m.qu m.ρ m.inv m.half 1 m.vol m.unit m.halves ez
  have ew:=density_response Z m.q m.u h m.qu m.uq m.ρ m.inv m.half 1 m.vol m.unit m.halves ez
  rw [scale_one] at ew
  have e:=derivative_pair Z (sm m.ρ m.u) (gradients D f f)
  change Z.d (pair _ _)=pair (entryD Z (sm m.ρ m.u)) _+pair _ (entryD (varDer V) (gradients D f f)) at e
  rw [ew,derivative_gradient,pair_plus_second] at e
  change V.v (pair _ _)=_ at e
  have pot:=derivative_potential Z a b f ha hb
  change V.v (scalarPotential a b f)=potentialSlope a b f*V.v f at pot
  change V.v m.inv=_ at er; change V.v m.ρ=_ at ev
  have half:V.v m.half=0:=d_half Z m.half m.halves
  have t:=congrArg (fun r:R=>r*A*m.inv*mom*V.v mom) m.halves
  simp only [matterDensity,matterMetricTangent,matterPhiTangent,phiVelocity,
    V.add,V.mul,pot,e,hA,hB,half,er,ev]
  change _=_+_*_
  grind

theorem matter_metric_scaled (D:Derivs R)(m:MetricData R)(A B a b f mom t:R)(h:Mat R):
    matterMetricTangent D m A B a b f mom (sm t h)=t*matterMetricTangent D m A B a b f mom h :=by
  simp only [matterMetricTangent,recipResponse,scaled_volume_response,scale_density_response,pair_sm];grind

theorem grad_symmetric (D:Derivs R)(m:MetricData R)(f z:R):
    pair (sm m.ρ m.u) (gradients D f z)=pair (sm m.ρ m.u) (gradients D z f) :=by
  simp only [pair,sm,gradients,three,m.us];grind

/-- Taking the difference before expanding the full Hamiltonian removes
all derivatives of the scalar velocity and all potential terms. What
survives is the true momentum density mom ∂ᵢφ in the metric shift. -/
theorem scalar_HH (D:Derivs R)(m:MetricData R)(A B a b f mom n s:R):
    n*matterPhiTangent D m B a b f (s*phiVelocity m A mom)-
    s*matterPhiTangent D m B a b f (n*phiVelocity m A mom)=
      A*B*mom*transportX D (shiftVector m.u (beta D n s)) f :=by
  let v:=phiVelocity m A mom
  have gg(t:R):
      matterPhiTangent D m B a b f t=
        B*pair (sm m.ρ m.u) (gradients D f t)+m.ρ*potentialSlope a b f*t:=by
    rw [matterPhiTangent,grad_symmetric D m t f]
    have b':=congrArg (fun r:R=>r*B*pair (sm m.ρ m.u) (gradients D f t)) m.halves
    grind
  rw [gg,gg]
  change n*(B*pair _ (gradients D f (s*v))+_)-s*(B*pair _ (gradients D f (n*v))+_)=_
  have term i j:
      n*(m.ρ*m.u i j*(D.d i f*D.d j (s*v)))-s*(m.ρ*m.u i j*(D.d i f*D.d j (n*v)))=
      A*mom*(m.u i j*beta D n s j)*D.d i f:=by
    have unit:=congrArg (fun r:R=>r*(A*mom*(m.u i j*beta D n s j)*D.d i f)) m.unit
    simp only [beta,v,phiVelocity,D.mul] at unit ⊢;grind
  have all:n*pair (sm m.ρ m.u) (gradients D f (s*v))-s*pair (sm m.ρ m.u) (gradients D f (n*v))=
      A*mom*transportX D (shiftVector m.u (beta D n s)) f :=by
    have summed:=congrArg (fun z:Mat R=>three fun i=>three (fun j=>z i j)) (funext (fun i=>funext (term i)))
    simp only [pair,sm,gradients,transportX,shiftVector,three] at summed ⊢;grind
  have scale:=congrArg (fun r:R=>B*r) all
  grind

#print axioms matter_full_derivative
#print axioms scalar_HH
end LQG.Canonical.CurvedADM
