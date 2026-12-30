import LQG.Kinematics.MatterTwoParticleFock

/-! The genuine parallel-transported fermion kinetic building block
on a single link: the one-particle hopping has blocks 0,U; U†,0.
On two identical fermions use its induced action on the second exterior
power, not a chosen phenomenological three-state matrix. Its restriction
to the entire N=2 Gauss sector is derived below. This selected graph
operator omits tetrad, inverse-volume and graph-changing operators of a
gravitational Dirac Hamiltonian. -/
namespace LQG.Kinematics.Matter.Fock
open TwoPetal
universe u
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
def modeSum (f:Mode→K):K:=f (false,false)+f (false,true)+f (true,false)+f (true,true)
def hop (U:U s) (x y:Mode):K:=
  match x.1,y.1 with
  | false,true=>entry U.val x.2 y.2
  | true,false=>entry (dagger s U.val) x.2 y.2
  | _,_=>0
def wedgeK (U:U s) (f:Mode→Mode→K) (x y:Mode):K:=
  modeSum fun m=>hop s U x m*f m y+hop s U y m*f x m
theorem wedge_preserves {f:Mode→Mode→K} (alt:Alternating f) (U:U s):
    Alternating (wedgeK s U f):=by
  intro x y;unfold wedgeK modeSum
  have h (m:Mode):hop s U y m*f m x+hop s U x m*f y m= -(hop s U x m*f m y+hop s U y m*f x m):=by
    have a:=alt x m;have b:=alt m y;grind
  dsimp only;rw [h,h,h,h];grind
def effective (c:Coeff K):Coeff K:=⟨2*c.separated,c.left+c.right,2*c.separated⟩
theorem compute_occupancies (U:U s) (c:Coeff K):
    restrict (wedgeK s U (array (field s c U)))=field s (effective c) U:=by
  have bar:=U.property.2;have det:=U.property.1;dsimp [M.det] at det
  apply Sector.ext
  · dsimp [restrict,wedgeK,modeSum,hop,entry,array,field,line,packet,eps,M.prod,M.scale,effective];grind
  · apply M.ext <;> dsimp [restrict,sample,wedgeK,modeSum,hop,array,field,line,packet,eps,M.prod,M.scale,effective] <;>
      rw [bar] <;> dsimp [entry,M.adj] <;> grind
  · dsimp [restrict,wedgeK,modeSum,hop,array,field,line,packet,eps,M.prod,M.scale,effective]
    rw [bar];dsimp [entry,M.adj];grind
theorem physical_hopping (U:U s) (c:Coeff K):
    wedgeK s U (array (field s c U))=array (field s (effective c) U):=by
  rw [←compute_occupancies, reconstruct s (wedge_preserves s (array_alt _) U)]
/-- Scalar exchange of site labels is implemented on the undecorated
occupations by swapping doubles; Pauli antisymmetry keeps the separated
state even. The open link must be reversed as well. -/
def swapCoeff (c:Coeff K):Coeff K:=⟨c.right,c.separated,c.left⟩
theorem from_exchange (a:U s) (c:Coeff K):
    (fun x y=>array (field s c a⁻¹) (moveSite x) (moveSite y))=array (field s (swapCoeff c) a):=by
  have h:=geometric_sign s c.separated a
  have a1:=congrArg M.a h;have a2:=congrArg M.b h;have a3:=congrArg M.c h;have a4:=congrArg M.d h
  dsimp only [trans,M.scale] at a1 a2 a3 a4
  funext p q;rcases p with ⟨x,i⟩;rcases q with ⟨y,j⟩
  cases x <;> cases y <;> cases i <;> cases j <;> dsimp [array,field,moveSite,entry,swapCoeff] <;> grind
theorem unchanged_under_exchange (c:Coeff K):effective (swapCoeff c)=swapCoeff (effective c):=by
  apply Coeff.ext <;> dsimp [effective,swapCoeff] <;> grind
#print axioms physical_hopping
#print axioms from_exchange
end LQG.Kinematics.Matter.Fock
