import LQG.Continuum.PachnerCubeNonlocal
import LQG.Continuum.PachnerCubeCausalChamber
/-! The actual Lorentzian 4→2 Gaussian weight (Borissova–Dittrich
arXiv:2303.07367v2, Eqs. 77–80), not just its D factor. In units of 2π,
the squared modulus of the one-loop bulk integral is 1/|H_01,01|.
Every pivot has the same strictly negative sign on the certificate:
there is no phase or branch ambiguity involved in this obstruction. -/
namespace LQG.Continuum.ReggeCube

def simplexVolume (k:Fin 64)(v:Nat):Rat:=(minor k.val v).natAbs/24
def globalD (k:Fin 64):Rat:=(D192 k.val:Rat)/192
def hessianPivot (k:Fin 64):Rat:=
 -(globalD k*simplexVolume k 0*simplexVolume k 1)/
   (48*simplexVolume k 2*simplexVolume k 3*simplexVolume k 4*simplexVolume k 5)
def gaussianSquared (k:Fin 64):Rat:= -1/hessianPivot k

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem sign_and_size (k:Fin 64):hessianPivot k<0 ∧ 0<gaussianSquared k ∧
 gaussianSquared k*(-hessianPivot k)=1:=by revert k;decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem one_loop_products_differ:
 ((masks false).map gaussianSquared).prod≠((masks true).map gaussianSquared).prod:=by decide +kernel

section
variable {α:Type u}[One α][Mul α][Std.Associative (α:=α) (·*·)]
 [Std.Commutative (α:=α) (·*·)][Std.LawfulLeftIdentity (α:=α) (·*·) 1]
private theorem transport_rat {X:Type v}(l:List X)(v:X→Rat)(embed:Rat→α)
 (one:embed 1=1)(mul:∀a b,embed (a*b)=embed a*embed b):
 (l.map (fun i=>embed (v i))).prod=embed ((l.map v).prod):=by
  induction l with
  | nil=>simp [one]
  | cons _ _ ih=>simp only [List.map_cons,List.prod_cons,ih,mul]

/-- Even squared absolute one-loop weights cannot be products over
proper simplices. Absolute edges/volumes, oriented components, and
arbitrary non-identical vertex-labelled functions are all allowed. -/
theorem one_loop_not_local (embed:Rat→α)(inj:∀a b,embed a=embed b→a=b)
 (one:embed 1=1)(mul:∀a b,embed (a*b)=embed a*embed b):
 ¬∃f:Fin 6→(Fin 5→Vec)→α,∀k:Fin 64,
 embed (gaussianSquared k)=((List.finRange 6).map (fun i=>f i (visible i k))).prod:=by
  rintro ⟨f,model⟩
  let F:=fun i k=>f i (visible i k)
  have q:=checkerboard_factors F (fun i k=>congrArg (f i) (visible_flip i k))
  change ((masks false).map (fun k=>((List.finRange 6).map (fun i=>f i (visible i k))).prod)).prod=
    ((masks true).map (fun k=>((List.finRange 6).map (fun i=>f i (visible i k))).prod)).prod at q
  simp only [←model,transport_rat _ _ embed one mul] at q
  exact one_loop_products_differ (inj _ _ q)
end
#print axioms sign_and_size
#print axioms one_loop_not_local
end LQG.Continuum.ReggeCube
