import LQG.Continuum.PachnerFiveOneOrbit
import LQG.Continuum.PachnerCubeNonlocal
/-! The 5→1 one-loop formula uses the *opposite* D sign from the 4→2
formula. Compute the true orbit Jacobian, the remaining Gaussian and their
gauge-choice-independent product on genuine Lorentzian embedded circuits.
See Borissova–Dittrich 2303.07367v2, Eqs.49,50,54,82–85.
The Gaussian Hessian formula is input; coordinate orbit and all numerical
factors here are evaluated before comparing different gauges. -/
namespace LQG.Continuum.ReggeCube.FiveOne
open LQG.Continuum.ReggeCube
def vol (k:Fin 64)(i:Nat):Rat:=(total k.val i:Rat)/24
def D (k:Fin 64):Rat:=
 let a:=fun i=>(lengthSq k.val 0 i:Rat)*vol k i;
 -(a 1+a 2+a 3+a 4+a 5)/4
def prodChild (k:Fin 64):Rat:=vol k 1*vol k 2*vol k 3*vol k 4*vol k 5
def H (k:Fin 64)(i j:Fin 5):Rat:=
 D k*vol k 0*vol k (i.val+1)*vol k (j.val+1)/(48*prodChild k)
def fp (k:Fin 64)(j:Fin 5):Rat:=(orbitMinor k.val j.val).natAbs
/-- Modulus squared of the Gaussian times the gauge Jacobian,
normalized by the common 2π and by a common gauge-orbit volume. -/
def reduced (k:Fin 64):Rat:=384^2*48*prodChild k/(D k*vol k 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem regular_orbit (k:Fin 64)(j:Fin 5):
 0<D k ∧ 0<H k j j ∧ fp k j=384*vol k (j.val+1) ∧ fp k j^2/(H k j j)=reduced k:=by
 revert k j;decide +kernel

/-- Rank one, evaluated against the actual maximal gauge minors rather
than suppressing the four genuine translation modes from the start. -/
theorem entire_bulk_hessian (k:Fin 64)(i j:Fin 5):
 H k i j=H k 0 0*(vol k (i.val+1)/vol k 1)*(vol k (j.val+1)/vol k 1):=by
 revert k i j;decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem residual_products_differ:
 ((masks false).map reduced).prod≠((masks true).map reduced).prod:=by decide +kernel

def fiveVisible (i:Fin 6)(k:Fin 64)(j:Fin 5):Vec:=point k.val (skip i.val j.val)
theorem forget_flip (i:Fin 6)(k:Fin 64):fiveVisible i (flip i k)=fiveVisible i k:=by
 funext j;revert i k j;decide +kernel

section
variable {α:Type u}[One α][Mul α][Std.Associative (α:=α) (·*·)]
 [Std.Commutative (α:=α) (·*·)][Std.LawfulLeftIdentity (α:=α) (·*·) 1]
private theorem push_prod {X:Type v}(l:List X)(v:X→Rat)(e:Rat→α)
 (o:e 1=1)(mul:∀a b,e (a*b)=e a*e b):
 (l.map (fun i=>e (v i))).prod=e ((l.map v).prod):=by
 induction l with
 | nil=>simp [o]
 | cons _ _ ih=>simp only [List.map_cons,List.prod_cons,ih,mul]

/-- The four physical gauge zero-modes have been handled before the
obstruction is tested. No choice among the five nonsingular gauge slices
can turn the renormalized absolute move weight into local factors. -/
theorem gauge_fixed_nonlocal (e:Rat→α)(inj:∀a b,e a=e b→a=b)
 (o:e 1=1)(mul:∀a b,e (a*b)=e a*e b):
 ¬∃f:Fin 6→(Fin 5→Vec)→α,∀k:Fin 64,
 e (reduced k)=((List.finRange 6).map (fun i=>f i (fiveVisible i k))).prod:=by
 rintro ⟨f,m⟩
 let F:=fun i k=>f i (fiveVisible i k)
 have q:=checkerboard_factors F (fun i k=>congrArg (f i) (forget_flip i k))
 change ((masks false).map (fun k=>((List.finRange 6).map (fun i=>f i (fiveVisible i k))).prod)).prod=
   ((masks true).map (fun k=>((List.finRange 6).map (fun i=>f i (fiveVisible i k))).prod)).prod at q
 simp only [←m,push_prod _ _ e o mul] at q
 exact residual_products_differ (inj _ _ q)
end
#print axioms regular_orbit
#print axioms gauge_fixed_nonlocal
end LQG.Continuum.ReggeCube.FiveOne
