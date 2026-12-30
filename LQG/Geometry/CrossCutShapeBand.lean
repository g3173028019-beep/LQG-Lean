import LQG.Geometry.MagneticCutTransitions
/-! Gauge-scalar dihedral observable J_inside dot J_outside. The
external face commutes with the actual Casimir of the cut, so inserting
it on the ket cannot destroy the vector selection rule for the internal
face. The result permits arbitrary spectator multiplicities on either
end. The scalar-field property used for doubled spin labels is only
torsion-freeness under multiplication by a nonzero integer. -/
namespace LQG.Geometry.CrossCutShapeBand
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.LabeledPauliEdges (Config Wf)
open LQG.Geometry.CollectiveFluxBrackets (flux_scale separate)
open LQG.Geometry.CutCasimirTransport
open LQG.Geometry.CutTransitionElements LQG.Geometry.MagneticCutTransitions
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Ring.intCast

def D (i h:R) (u w:List A) (f:Wf A R) :=
 triple (J i h u .x (J i h w .x f)) (J i h u .y (J i h w .y f)) (J i h u .z (J i h w .z f))

theorem separate_J (i h:R) (ii:i*i= -1) (v w:List A) (hw:w.Nodup)
 (dis:∀p,p∈v→p∉w) (a b:Axis) (f:Wf A R):
 J i h v a (J i h w b f)=J i h w b (J i h v a f) := by
 have E:=separate i ii v w hw dis a b f
 funext s
 have scl (V:List A) (k:Axis) (g:Wf A R):
   LQG.Geometry.CollectiveFluxBrackets.flux i V k (sm h g)=sm h (LQG.Geometry.CollectiveFluxBrackets.flux i V k g):=flux_scale i V k h g
 simp only [J,scl,sm,E]

theorem distinct_cas (i h:R) (ii:i*i= -1) (v w:List A) (hw:w.Nodup)
 (dis:∀p,p∈v→p∉w) (a:Axis) (f:Wf A R):
 cas (J i h v) (J i h w a f)=J i h w a (cas (J i h v) f) := by
 simp only [cas,triple,sq,map_add _ (Jlin i h w a),separate_J i h ii v w hw dis]

theorem pair_annihilator (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v w:List A)
 (hv:v.Nodup) (hw:w.Nodup) (hu:∀a,a∈u→a∈v) (dis:∀p,p∈v→p∉w)
 (F:Wf A R→R) (LF:scalarLin F) (f:Wf A R) (source target:R)
 (ket:cas (J i h v) f=sm source f) (bra:∀ψ,F (cas (J i h v) ψ)=target*F ψ):
 (target-source)*((target-source)^2-2*(target-source)-4*source)*F (D i h u w f)=0 := by
 have g(k:Axis):cas (J i h v) (J i h w k f)=sm source (J i h w k f) := by
  rw [distinct_cas i h ii v w hw dis,ket,map_sm _ (Jlin i h w k)]
 have step (k:Axis):=(physical_casimir_selection i h ii hh u v hv hu F LF (J i h w k f) source target (g k) bra k)
 have a:=step .x;have b:=step .y;have c:=step .z
 simp only [D,triple,f_add _ LF];grind

def cas4 (n:Nat):Int:=(n:Int)*(n+2)
def six (m n:Nat):Int:=
 ((m:Int)-n)*((m:Int)+n+2)*((m:Int)-n-2)*((m:Int)+n+4)*((m:Int)-n+2)*((m:Int)+n)
theorem six_factors (m n:Nat):
 let d:=cas4 m-cas4 n
 d*(d^2-8*d-16*cas4 n)=six m n := by simp only [cas4,six];grind

theorem bands (m n:Nat):six m n=0 ↔ m=n ∨ m=n+2 ∨ n=m+2 := by
 simp only [six,Int.mul_eq_zero]
 omega

/-- In the physical C coefficients (indeed any torsion-free commutative
coefficient ring containing 1/2 and i), forbidden doubled-spin pairs
have zero measured amplitude; no analytic limit is invoked. -/
theorem nearest (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v w:List A)
 (hv:v.Nodup) (hw:w.Nodup) (hu:∀a,a∈u→a∈v) (dis:∀p,p∈v→p∉w)
 (F:Wf A R→R) (LF:scalarLin F) (f:Wf A R) (source target:R) (m n:Nat)
 (Hs:4*source=(cas4 n:R)) (Ht:4*target=(cas4 m:R))
 (ket:cas (J i h v) f=sm source f) (bra:∀ψ,F (cas (J i h v) ψ)=target*F ψ)
 (tf:∀(b:Int)(x:R),b≠0→(b:R)*x=0→x=0)
 (no:¬(m=n ∨ m=n+2 ∨ n=m+2)):F (D i h u w f)=0 := by
 have z:=pair_annihilator i h ii hh u v w hv hw hu dis F LF f source target ket bra
 have eq:=congrArg (fun x:Int=>(x:R)) (six_factors m n)
 simp only [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_pow] at eq
 have e:(cas4 m:R)-(cas4 n:R)=4*(target-source):=by grind
 have C:(six m n:R)=64*((target-source)*((target-source)^2-2*(target-source)-4*source)) := by
  rw [←eq,e,←Hs];grind
 apply tf (six m n) _ (fun h0=>no ((bands _ _).mp h0))
 rw [C];grind

#print axioms pair_annihilator
#print axioms nearest
end LQG.Geometry.CrossCutShapeBand
