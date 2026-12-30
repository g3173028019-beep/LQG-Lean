import LQG.Kinematics.TrefoilFluxMonodromy
import LQG.Kinematics.HiddenOrderedFineLinks
/-! On the initially identity-monodromy fiber the five hidden prefix
frames can be averaged independently before applying the sixth (seam)
kick. A pure quaternion pulse has zero fundamental mean after one
independent frame, but its triplet character is an eigenfunction with
eigenvalue -1/3. Thus the six signed physical punctures do not give a
Haar output even though every fundamental trace is attainable. This
receipt isolates the polynomial/Haar calculation; the actual measure
coordinate change is a separate measure-theoretic adapter. -/
namespace LQG.Kinematics.Trefoil.Fiber
universe u
open Lean.Grind PetalOrientation PetalOrientation.Tetra
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Mean (R:Type u) [CommRing R] extends Average R where
  scale:∀c:R,∀{f:Spin R→R},Poly f→I (fun x=>c*f x)=c*I f
def mixed (k m x:Spin R):Spin R:=x*k*x⁻¹*m
def triplet (m:Spin R):R:=m.val.tr*m.val.tr-1
def fundamental (m:Spin R):R:=m.val.tr
def act (M:Mean R) (k:Spin R) (f:Spin R→R) (m:Spin R):R:=M.I (fun x=>f (mixed k m x))
def chain (M:Mean R) : List (Spin R)→(Spin R→R)→Spin R→R
  | [],f=>f
  | k::ks,f=>act M k (chain M ks f)
private theorem twohb:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
private theorem mid {k:Spin R} (pure:k.val.tr=0) (m:Spin R):midpoint k m=0:=by
  dsimp [Q.tr] at pure;dsimp [midpoint];grind
theorem mean_zero (M:Mean R) {k:Spin R} (pure:k.val.tr=0) (m:Spin R):act M k fundamental m=0:=by
  have e:=M.expectation (2:R)⁻¹ twohb k m;rw [mid pure m] at e
  change M.I (probe k m)=0;grind
theorem one_triplet (M:Mean R) {k:Spin R} (pure:k.val.tr=0) (m:Spin R):
    act M k triplet m=(-(3:R)⁻¹)*triplet m:=by
  have e:=M.conditional_spread (2:R)⁻¹ twohb k m;rw [pure] at e
  have cent:squared k m=(fun x=>probe k m x*probe k m x):=by
    funext x;unfold squared;rw [mid pure m];grind
  rw [cent] at e
  let f:=fun x=>probe k m x*probe k m x
  have pair:Poly f:=(Poly.observe k m).mul (Poly.observe k m)
  have obs:(fun x=>triplet (mixed k m x))=(fun x=>f x+(-1:R)):=by
    funext x;change probe k m x*probe k m x-1=probe k m x*probe k m x+ -1;grind
  unfold act;rw [obs,M.plus pair (Poly.constant _),M.norm]
  have c:=Field.mul_inv_cancel (a:=(3:R)) (by grind)
  dsimp only [f,triplet];grind
theorem all_triplets (M:Mean R) (ks:List (Spin R)) (pure:∀k∈ks,k.val.tr=0) (m:Spin R):
    chain M ks triplet m=(-(3:R)⁻¹)^ks.length*triplet m:=by
  induction ks generalizing m with
  | nil=>change triplet m=(-(3:R)⁻¹)^0*triplet m;grind
  | cons k ks ih=>
    have pk:=pure k (List.mem_cons_self)
    have rest:∀a∈ks,a.val.tr=0:=fun a h=>pure a (List.mem_cons_of_mem _ h)
    have funEq:chain M ks triplet=(fun v=>(-(3:R)⁻¹)^ks.length*triplet v):=funext (ih rest)
    change act M k (chain M ks triplet) m=_
    rw [funEq];unfold act
    have pol:Poly (fun x=>triplet (mixed k m x)):=((Poly.observe k m).mul (Poly.observe k m)).sub (Poly.constant 1)
    rw [M.scale _ pol]
    change _*act M k triplet m=_
    rw [one_triplet M pk,List.length_cons,Semiring.pow_succ];grind

/-- For the six-site closed segment based at E the first five signed
orders are +,-,+,-,+ and the remaining terminal factor is -.
On the identity-monodromy fiber the last factor is k inverse. -/
def five (k:Spin R):List (Spin R):=[k,k⁻¹,k,k⁻¹,k]
theorem six_moment (M:Mean R) (k:Spin R) (pure:k.val.tr=0):
    243*chain M (five k) triplet k⁻¹=1:=by
  have purei:k⁻¹.val.tr=0:=pure
  have ok:∀a∈five k,a.val.tr=0:=by
    intro a h;simp only [five,List.mem_cons,List.not_mem_nil] at h;grind
  rw [all_triplets M _ ok]
  have inv:=Field.mul_inv_cancel (a:=(3:R)) (by grind)
  change 243*((-(3:R)⁻¹)^5*(_*_ -1))=1
  rw [purei];grind
#print axioms mean_zero
#print axioms one_triplet
#print axioms six_moment
end LQG.Kinematics.Trefoil.Fiber
