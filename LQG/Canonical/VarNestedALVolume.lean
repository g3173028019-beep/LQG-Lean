import LQG.Canonical.VarActualNestedCones
/-! Specialize the non-vacuous arbitrary-axis result to the actual
regular four-half-spin K5 reference parent. The "local factor" below
is the product only of the successive inverse density eigenvalues on
one pure electric displacement history, not a full H^n matrix element. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def initial(k:R):Frame R:=⟨fun i=>mul k (starA i),fun _=>1,1,1⟩
theorem tetra_geom (k:R)(norm:3*k^2=1):Geom (initial k):=by
   refine ⟨?_,?_,?_⟩
   · intro j;cases j <;>dsimp only [initial,dot,starA,mul] <;>grind
   · intro j hj;rcases hj with F|F|F <;>subst j <;>dsimp only [initial,four,mul,starA] <;>grind
   · have kn:k≠0:=by intro h;rw [h] at norm;grind
     have k3:k^3≠0:=by
      intro z;have p:=congrArg (fun t:R=>k*t) norm;grind
     intro j;cases j <;>dsimp only [minor,initial,mul,starA,triple] <;>grind

theorem tetra_exists (S:Roots R):∃k:R,0<k ∧ 3*k^2=1:=by
  let u:=S.f 3
  have n:0≤u:=S.nonneg 3 (by grind)
  have eq:u^2=3:=S.sq 3 (by grind)
  have p:0<u:=by
    apply Classical.byContradiction;intro b
    have z:u=0:=by grind
    rw [z] at eq;grind
  have inv:=Field.mul_inv_cancel (Preorder.ne_of_gt p)
  have ip:0<u⁻¹:=by
     apply Classical.byContradiction;intro h
     have le:=OrderedRing.mul_nonneg n (show 0≤ -u⁻¹ by grind);grind
  have id:=congrArg (fun x:R=>x^2) inv
  have ui:=congrArg (fun x:R=>x*(u⁻¹)^2) eq
  exact ⟨u⁻¹,ip,by grind⟩

theorem physical_histories (S:Roots R)(axes:Nat→Ray)(n:Nat):∃k:R,0<k ∧ 3*k^2=1 ∧ ∃G:Frame R,
    Trace (initial k) axes n G ∧ Geom G ∧
    (∃t:R,(t=1 ∨ t= -1) ∧ ∀j,orient (minor G.rays j)=signRead (axes 0) j t) ∧
    (four (fun j=>orient (minor G.rays j)))^2=4:=by
  obtain ⟨k,kp,id⟩:=tetra_exists S
  refine ⟨k,kp,id,realizable S (initial k) (tetra_geom k id) (by change (0:R)<1;grind) ?_ axes n⟩
  intro j;dsimp [initial];grind

/-- α³|σ| b = a³ for the usual inverse-density α=a/V^(2/3),
when V²=b|σ| at the fixed nonzero intertwiner. No chosen cube root
is required to compare the factors. -/
theorem density_factor (lambda alpha b a:R)(bp:b≠0)(parent:4*b*lambda^3=a^3)
    (child:2*b*alpha^3=a^3):alpha^3=2*lambda^3:=by
   have eq:=congrArg (fun x:R=>x*b⁻¹) (parent.trans child.symm)
   have id:=Field.mul_inv_cancel bp
   have i:=congrArg (fun x:R=>4*lambda^3*x) id
   have j:=congrArg (fun x:R=>2*alpha^3*x) id;grind
def product (a:Nat→R):Nat→R|0=>1|n+1=>product a n*a n
theorem route_factor (a:Nat→R)(lambda:R)(parent:a 0=lambda)(child:∀n,(a (n+1))^3=2*lambda^3)(n:Nat):
    (product a (n+1))^3=(2:R)^n*(lambda^3)^(n+1):=by
    induction n with
    | zero=>simp only [product,parent,Semiring.pow_zero,Semiring.pow_succ];grind
    | succ n ih=>
       have m:=congrArg (fun x:R=>x*(a (n+1))^3) ih
       have j:=congrArg (fun x:R=>(2:R)^n*(lambda^3)^(n+1)*x) (child n)
       rw [product,Semiring.pow_succ (a:=2),Semiring.pow_succ (a:=lambda^3) (n:=n+1)]
       grind
#print axioms physical_histories
#print axioms route_factor
end LQG.Canonical.VarReadout.Cofactor
