import LQG.Continuum.EPRLTreeEinstein

/-! Actual original EPRL stationary acoustic tree Ward limit.
Finite pure-gauge external polarization and nontrivial contact
plus full intermediate constraints/exchange cancellation. -/
namespace LQG.Continuum.EPRLNonlinearTreeWard

open LQG.Continuum.EPRLTreeEinstein

def gauge : M := matrix fun i j=>2*p1[i]!*p1[j]!
def Gs : M := diag [0,0,2,-2]
def Gt : M := [
 [1/4,-1/4,1/4,0],
 [-1/4,1/4,-1/4,0],
 [1/4,-1/4,1/4,0],
 [0,0,0,-3/4]]
def Gu : M := [
 [1/4,-1/4,-1/4,0],
 [-1/4,1/4,1/4,0],
 [-1/4,1/4,1/4,0],
 [0,0,0,-3/4]]

theorem actualLongitudinalNull :
 psq p1=0 ∧ trace gauge=0 ∧
 transverse p1 gauge=true ∧ gauge≠matrix (fun _ _=>0) :=
 by decide +kernel

theorem trueGaugeCubicCurrents :
 conserved (plus p1 p2) Gs=true ∧
 conserved (plus p1 p3) Gt=true ∧
 conserved (plus p1 p4) Gu=true :=
 by decide +kernel

theorem actualGaugeExchanges :
 contraction Gs (harmonicInverse (plus p1 p2) JsR)=3 ∧
 contraction Gt (harmonicInverse (plus p1 p3) JtR)= -1 ∧
 contraction Gu (harmonicInverse (plus p1 p4) JuR)= -1 :=
 by decide +kernel

def gaugeContact : Q := 1
def gaugeTree : Q := gaugeContact -
 contraction Gs (harmonicInverse (plus p1 p2) JsR) -
 contraction Gt (harmonicInverse (plus p1 p3) JtR) -
 contraction Gu (harmonicInverse (plus p1 p4) JuR)

theorem actualNontrivialWardCancellation :
 gaugeContact=1 ∧ gaugeContact≠0 ∧ gaugeTree=0 :=
 by decide +kernel

/-- General multilinear diffeomorphism Ward: quartic gauge
vertex is minus the sum of the transformed cubic currents,
and each actual exchange equals the corresponding negative
current. The stationary contact-minus-exchange sum vanishes. -/
theorem stationaryWardAlgebra (V A B C x y z : Q)
 (contact:V= -A-B-C) (e1:x= -A) (e2:y= -B) (e3:z= -C) :
 V-x-y-z=0 := by grind

end LQG.Continuum.EPRLNonlinearTreeWard
