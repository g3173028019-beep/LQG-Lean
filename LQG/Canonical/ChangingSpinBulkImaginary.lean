import LQG.Canonical.ChangingSpinBulkGreen
/-! Produce the comparison root rather than assuming it. On z=g+i y
take m=−i v, y=v⁻¹−v. These points sweep a full vertical ray when
0<v≤1/4. The boundary value is the negative-imaginary semicircle branch.
We also identify the scaled Green coordinate with the unit-source
solution of every signed Dirichlet matrix, not a toy radial matrix. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
abbrev branch (L:Lift R K)(v:R):K:= -(L.I*L.f v)
theorem norm_i (L:Lift R K)(N:Magnitude K R)(embed:∀r:R,0≤r→N.norm (L.f r)=r):N.norm L.I=1:=by
  have one:=embed 1 (by grind);rw [L.one] at one
  have eq:=congrArg N.norm L.ii;simp only [N.product,N.neg,one] at eq
  exact Std.le_antisymm (sqrt_order _ _ (by grind) (by grind))
    (sqrt_order _ _ (N.nn L.I) (by grind))
theorem branch_value (L:Lift R K)(N:Magnitude K R)(embed:∀r:R,0≤r→N.norm (L.f r)=r)
    (v:R)(vp:0<v)(small:4*v≤1):
    let y:=v⁻¹-v;let m:=branch L v
    0<y ∧ 8*(y⁻¹)^2≤1 ∧ (upper L 0 y-m)*m=1 ∧ N.norm m≤y⁻¹:=by
  let y:=v⁻¹-v;let m:=branch L v
  have one:=Field.mul_inv_cancel (Preorder.ne_of_gt vp)
  have e:y*v+v^2=1:=by dsimp only [y];grind
  have ip:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr vp)
  have b:=OrderedRing.mul_le_mul_of_nonneg_right small ip
  have three:3≤y:=by dsimp only [y];grind
  have yp:0<y:=by grind
  have yi:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have uy:=Field.mul_inv_cancel (Preorder.ne_of_gt yp)
  have s:=OrderedRing.mul_le_mul_of_nonneg_right three yi
  have h:0≤1-3*y⁻¹:=by grind
  have k:=OrderedRing.mul_nonneg h (show 0≤1+3*y⁻¹ by grind)
  have p:=OrderedRing.mul_le_mul_of_nonneg_right (show y*v≤1 by have vv:0≤v^2:=OrderedRing.sq_nonneg;grind) yi
  have ee:=congrArg L.f (show (y+v)*v=1 by grind)
  rw [L.mul,L.add,L.one] at ee
  have ii:=congrArg (fun a:K=>a*((L.f y+L.f v)*L.f v)) L.ii
  change 0<y ∧ 8*(y⁻¹)^2≤1 ∧ (upper L 0 y-m)*m=1 ∧ N.norm m≤y⁻¹
  refine ⟨yp,by have t:0≤(y⁻¹)^2:=OrderedRing.sq_nonneg;grind,?_,?_⟩
  · dsimp only [m,branch,upper];rw [L.zero];grind
  · dsimp only [m,branch];rw [N.neg,N.product,norm_i L N embed,embed _ (Preorder.le_of_lt vp)]
    have u:=congrArg (fun a:R=>v*a) uy;grind
abbrev hopScaled {J:RatLift R}(L:Lift R K)(Q:Roots J)(T u:Nat)(b:Bool):K:=
  L.f (scale T*signed Q u b)
theorem signed_column {J:RatLift R}(L:Lift R K)(Q:Roots J)(T:Nat)(g x y:R)(hy:0<y)(D:Nat):
    ∃f:V D→K, f .root=greenScaled L Q T g x y D T ∧
    ∀p,pencil nextT (diagonal L (fun u=>x-g*casScaled Q T u) y) (hopScaled L Q T) D T f p=spike 1 p:=by
  let a:=hopScaled L Q T;let w:=wtScaled Q T;let G:=greenScaled L Q T g x y
  have sq(u:Nat)(b:Bool):a u b*a u b=L.f (w u b):=by
    change (L.f (_*_))*(L.f (_*_))=L.f (_^2*_^2)
    rw [←L.mul];apply congrArg L.f;grind
  have wn(u:Nat)(b:Bool):0≤w u b:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  refine ⟨fieldColumn nextT a G D T,rfl,?_⟩
  exact homogeneous L nextT _ w y hy wn a sq D T

theorem vertical_compare {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(d k T:Nat)(high:k+1≤T):
    let y:=v⁻¹-v;let h:=y⁻¹;let e:=variation (R:=R) k T
    N.norm (greenScaled L Q T g g y (d+k) T-branch L v)≤2*h^2*(G*e+3*e*h)+2*h*(4*h^2)^k:=by
  obtain ⟨yp,freq,sol,cap⟩:=branch_value L N embed v vp small
  exact semicircle_compare L N Q embed coords g G g _ hg yp d k T high freq _
    (by rw [show g-g=0 by grind];exact sol) cap
#print axioms branch_value
#print axioms signed_column
#print axioms vertical_compare
end LQG.Canonical.BulkSpin
