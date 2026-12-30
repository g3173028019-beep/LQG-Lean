import LQG.Canonical.ChangingSpinBulkWindow
/-! Uniform high-spin Green law. After dividing the physical forward
Hamiltonian by its starting j, the comparison denominator is the
unit-variance semicircle cavity equation m(z-g-m)=1. The error is
uniform in ALL extra generations, not merely pointwise in a fixed
finite tree. This leaf is a quantitative norm estimate for the actual
finite Schur kernel, not a real-axis spectrum or inward-edge formula. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {K R S:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
theorem lift_interval (L:Lift R K)(N:Magnitude K R)(pos:∀r:R,0≤r→N.norm (L.f r)=r)
    (x e:R)(lo:-e≤x)(hi:x≤e):N.norm (L.f x)≤e:=by
  by_cases h:0≤x
  · rw [pos _ h];exact hi
  · have h0:0≤ -x:=by grind
    have a:=L.sub 0 x;simp only [L.zero] at a
    rw [show (0:R)-x= -x by grind,show (0:K)-L.f x= -L.f x by grind] at a
    have b:=pos (-x) h0;rw [a,N.neg] at b;grind

theorem scaled_cap (L:Lift R K)(N:Magnitude K R)(next:S→Bool→S)(sh:S→R)(w:S→Bool→R)(y:R)(hy:0<y)
    (wn:∀s b,0≤w s b)(coords:∀p,N.norm (value L p)^2=size p)(n s):
    N.norm (scalar L next sh w y n s)≤y⁻¹:=by
  let p:=green next sh w y n s
  have h:=uniform_disk next sh w y hy wn n s
  change y^2*size p≤1 at h
  rw [←coords] at h
  have r:y*N.norm (value L p)≤1:=by
    apply Classical.byContradiction;intro no
    have gt:1<y*N.norm (value L p):=by grind
    have dd:=OrderedRing.mul_lt_mul_of_pos_right gt (show 0<y*N.norm (value L p) by grind);grind
  have iv:=Field.inv_mul_cancel (Preorder.ne_of_gt hy)
  have t:=OrderedRing.mul_le_mul_of_nonneg_left r (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hy))
  rw [←Semiring.mul_assoc,iv,Semiring.one_mul,Semiring.mul_one] at t;exact t

abbrev greenScaled {J:RatLift R}(L:Lift R K)(Q:Roots J)(T:Nat)(g x y:R):Nat→Nat→K:=
  scalar L nextT (fun u=>x-g*casScaled Q T u) (wtScaled Q T) y
theorem semicircle_compare {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G x y:R)(hg:-G≤g ∧ g≤G)(hy:0<y)(d k T:Nat)(high:k+1≤T)(freq:8*(y⁻¹)^2≤1)
    (m:K)(stat:(upper L (x-g) y-m)*m=1)(mc:N.norm m≤y⁻¹):
    let h:=y⁻¹;let e:=variation (R:=R) k T
    N.norm (greenScaled L Q T g x y (d+k) T-m)≤2*h^2*(G*e+3*e*h)+2*h*(4*h^2)^k:=by
  let sh:=fun u=>x-g*casScaled Q T u
  let w:=wtScaled Q T
  let z:=fun u=>upper L (sh u) y;let z₀:=upper L (x-g) y
  let e:=variation (R:=R) k T;let h:=y⁻¹;let A:=greenScaled L Q T g x y
  have wn(u:Nat)(b:Bool):0≤w u b:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have cap(n s):N.norm (A n s)≤h:=scaled_cap L N nextT sh w y hy wn coords n s
  have rows(n s):(z s-(kw L w s true*A n (nextT s true)+kw L w s false*A n (nextT s false)))*A (n+1) s=1:=
    schur_unit L nextT sh w y hy wn (n+1) s
  have ep:= (variation_size Q k T high).1
  change 0≤e at ep
  have gp:0≤G:=by grind
  have goods(p:V k):
    let u:=tip nextT T p
    N.norm (z₀-z u)≤G*e ∧
      N.norm (kw L w u true+kw L w u false-1)≤3*e ∧ N.norm (kw L w u true)+N.norm (kw L w u false)≤4:=by
    let u:=tip nextT T p;let v:=casScaled Q T u
    obtain ⟨nn,l,r,sum,lo,hi,cap⟩:=actual_window Q k T high p
    change 1-e≤v at l;change v≤1+e at r
    have diff:z₀-z u=L.f (g*(v-1)):=by
      dsimp only [z,z₀,sh,upper,v];simp only [L.sub,L.mul,L.one];grind
    have bnd:-G*e≤g*(v-1) ∧ g*(v-1)≤G*e:=by
      by_cases h:0≤g
      · have u1:=OrderedRing.mul_le_mul_of_nonneg_left (show -e≤v-1 by grind) h
        have u2:=OrderedRing.mul_le_mul_of_nonneg_left (show v-1≤e by grind) h
        have v1:=OrderedRing.mul_le_mul_of_nonneg_right hg.2 ep
        constructor <;>grind
      · have np:0≤ -g:=by grind
        have u1:=OrderedRing.mul_le_mul_of_nonneg_left (show -e≤v-1 by grind) np
        have u2:=OrderedRing.mul_le_mul_of_nonneg_left (show v-1≤e by grind) np
        have v1:=OrderedRing.mul_le_mul_of_nonneg_right hg.1 ep
        constructor <;>grind
    change _ ∧ N.norm (L.f (w u true)+L.f (w u false)-1)≤3*e ∧
      N.norm (L.f (w u true))+N.norm (L.f (w u false))≤4
    rw [diff,←L.add,←L.one,←L.sub,embed _ (wn _ true),embed _ (wn _ false)]
    change w u true+w u false=v^2 at sum
    rw [sum];exact ⟨lift_interval L N embed _ _ (by grind) bnd.2,
      lift_interval L N embed _ _ (by change -3*e≤v^2-1 at lo;grind) hi,cap⟩
  have c:0≤4*h^2:=by have p:0≤h^2:=OrderedRing.sq_nonneg;grind
  have cmp:=ball N nextT z (kw L w) A z₀ m h (G*e) (3*e) 4 (4*h^2) rows stat cap mc
    (OrderedRing.mul_nonneg gp ep) (by grind) (by grind) c (by dsimp [h];grind) (by grind) k d T goods
  change N.norm (A (d+k) T-m)≤2*h^2*(G*e+3*e*h)+2*h*(4*h^2)^k
  grind
#print axioms scaled_cap
#print axioms semicircle_compare
end LQG.Canonical.BulkSpin
