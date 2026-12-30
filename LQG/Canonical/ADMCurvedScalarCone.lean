import LQG.Canonical.ADMCurvedMatterClosure
/-! Independently calculate the scalar characteristic speed from its
Hamilton equations. On a frozen curved background at N=1, shift=0,
the full second-spatial-derivative coefficient is A B qⁱʲ; all
metric/potential derivative terms carry strictly fewer derivatives
of the scalar. This recovers the coefficient detected by H-H. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def fieldCurrent (D:Derivs R)(m:MetricData R)(B f:R)(i:Ix):R:=
  three (fun j=>B*(m.ρ*m.u i j)*D.d j f)
def momentumEvolution (D:Derivs R)(m:MetricData R)(B a b f n:R):R:=
  ordinaryDiv D (fun i=>n*fieldCurrent D m B f i)-n*m.ρ*potentialSlope a b f

/-- With an arbitrary smearing the true variational derivative is
Euler's equation plus an explicit boundary term. No frozen-coefficient
replacement before computing the divergence. -/
theorem scalar_green (D:Derivs R)(m:MetricData R)(B a b f z n:R):
    n*matterPhiTangent D m B a b f z=
      ordinaryDiv D (fun i=>z*(n*fieldCurrent D m B f i))-
      z*momentumEvolution D m B a b f n :=by
  have sym:=grad_symmetric D m z f
  have e:=congrArg (fun r:R=>r*B*pair (sm m.ρ m.u) (gradients D f z)) m.halves
  have sv:B*pair (sm m.ρ m.u) (gradients D f z)=
      three (fun i=>fieldCurrent D m B f i*D.d i z) :=by
    simp only [pair,sm,gradients,fieldCurrent,three,m.us];grind
  have left:matterPhiTangent D m B a b f z=
      three (fun i=>fieldCurrent D m B f i*D.d i z)+m.ρ*potentialSlope a b f*z:=by
    rw [matterPhiTangent,sym,←sv];grind
  rw [left]
  simp only [ordinaryDiv,momentumEvolution,D.mul,three];grind

def scalarPrincipal (D:Derivs R)(m:MetricData R)(f:R):R:=
  three (fun i=>three (fun j=>m.u i j*D.d i (D.d j f)))
def scalarFirstOrder (D:Derivs R)(m:MetricData R)(A B a b f:R):R:=
  A*m.inv*(three (fun i=>three (fun j=>D.d i (B*(m.ρ*m.u i j))*D.d j f))-
    m.ρ*potentialSlope a b f)

/-- On a time-independent background and constant kinetic prefactor
in time, φ̇=AΠ/ρ and this is φ̈ after eliminating Π̇ by its independently
derived Euler equation. B may vary spatially: its spatial derivatives
are explicit first-order terms, never part of the characteristic cone. -/
theorem wave_principal (D:Derivs R)(m:MetricData R)(A B a b f:R):
    A*m.inv*momentumEvolution D m B a b f 1 =
      A*B*scalarPrincipal D m f+scalarFirstOrder D m A B a b f :=by
  have o i:D.d i 1=0:=d_one (spatialDer D i)
  have cancel:=congrArg (fun z:R=>A*B*z*scalarPrincipal D m f) m.unit
  simp only [scalarPrincipal,three] at cancel
  simp only [momentumEvolution,ordinaryDiv,fieldCurrent,three_d,D.mul,o,scalarPrincipal,scalarFirstOrder]
  simp only [three]
  grind

/-- The source pairing of the principal symbol at any test covector.
When the total constraint closes, A B can be replaced by the single
σ that controls the gravitational H-H deformation. -/
def characteristic (m:MetricData R)(A B:R)(v:Vec R):R:=
  A*B*three (fun i=>three (fun j=>m.u i j*v i*v j))
theorem shared_characteristic (m:MetricData R)(A B σ:R)(cone:A*B=σ)(v:Vec R):
    characteristic m A B v=σ*three (fun i=>v i*shiftVector m.u v i) :=by
  rw [characteristic,cone];simp only [shiftVector,three];grind

#print axioms scalar_green
#print axioms wave_principal
end LQG.Canonical.CurvedADM
