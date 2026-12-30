import LQG.Canonical.ADMCurvedScalarMatter
/-! Exact combined gravity+scalar constraint, allowing independent
gravitational DeWitt coefficient σ and scalar inverse/gradient
coefficients A,B. The ordinary universal momentum RHS closes precisely
when their product matches σ, on data detecting the matter shift. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def matterShift (D:Derivs R)(x:Vec R)(f mom:R):R:=mom*transportX D x f
def coupledTangent (D:Derivs R)(m:MetricData R)(p:Mat R)(σ Λ A B a b f mom l:R):R:=
  let h:=sm (l*σ) (velocity m p)
  signedMetricTangent D m p h σ Λ+matterMetricTangent D m A B a b f mom h+
    matterPhiTangent D m B a b f (l*phiVelocity m A mom)
def coupledHH (D:Derivs R)(m:MetricData R)(p:Mat R)(σ Λ A B a b f mom n s:R):R:=
  n*coupledTangent D m p σ Λ A B a b f mom s-
  s*coupledTangent D m p σ Λ A B a b f mom n

/-- The cross metric-Hamiltonian response explicitly cancels, pointwise.
The interaction potential, its derivative, and the cosmological term do
not pollute either the structure function or this cancellation. -/
theorem coupled_HH (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ A B a b f mom n s:R)(cs:spatialConstant D σ):
    let x:=shiftVector m.u (beta D n s)
    coupledHH D m p σ Λ A B a b f mom n s=
      σ*shiftDensity D m p x+A*B*matterShift D x f mom+
       ordinaryDiv D (fun i=>σ*(-2*flux p (beta D n s) i)) :=by
  have g:=curved_signature_HH D m p ps σ Λ n s cs
  have c:=scalar_HH D m A B a b f mom n s
  unfold signedCanonical at g
  simp only [coupledHH,coupledTangent,matter_metric_scaled,matterShift]
  grind

theorem closure_defect (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ A B a b f mom n s:R)(cs:spatialConstant D σ):
    let x:=shiftVector m.u (beta D n s)
    coupledHH D m p σ Λ A B a b f mom n s-
        (σ*(shiftDensity D m p x+matterShift D x f mom)+
         ordinaryDiv D (fun i=>σ*(-2*flux p (beta D n s) i)))=
      (A*B-σ)*matterShift D x f mom :=by
  rw [coupled_HH D m p ps σ Λ A B a b f mom n s cs];grind

theorem universal_scalar_HH (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ A B a b f mom n s:R)(cs:spatialConstant D σ)(cone:A*B=σ):
    let x:=shiftVector m.u (beta D n s)
    coupledHH D m p σ Λ A B a b f mom n s=
       σ*(shiftDensity D m p x+matterShift D x f mom)+
        ordinaryDiv D (fun i=>σ*(-2*flux p (beta D n s) i)) :=by
  rw [coupled_HH D m p ps σ Λ A B a b f mom n s cs,cone];grind

/-- At a configuration where the matter momentum projection is a unit,
the equality itself forces the same σ, without division in a field. -/
theorem closure_forces_cone (D:Derivs R)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (σ Λ A B a b f mom n s t:R)(cs:spatialConstant D σ)
    (unit:matterShift D (shiftVector m.u (beta D n s)) f mom*t=1)
    (cl:coupledHH D m p σ Λ A B a b f mom n s=
       σ*(shiftDensity D m p (shiftVector m.u (beta D n s))+
          matterShift D (shiftVector m.u (beta D n s)) f mom)+
         ordinaryDiv D (fun i=>σ*(-2*flux p (beta D n s) i))):
    A*B=σ :=by
  have d:=closure_defect D m p ps σ Λ A B a b f mom n s cs
  dsimp only [] at d
  rw [cl] at d
  have e:=congrArg (fun v:R=>v*t) d
  have z:=congrArg (fun v:R=>(A*B-σ)*v) unit
  grind

#print axioms coupled_HH
#print axioms closure_forces_cone
end LQG.Canonical.CurvedADM
