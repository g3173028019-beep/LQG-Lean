import LQG.Canonical.ChangingSpinBulkImaginary
/-! Bounds for any nearby cone, with all cones measured in the SAME
initial spin unit. This matters when an interior word Green function
also contains the incoming (parent) response. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP SpinForm ConePencil
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
theorem can_reach (k T u:Nat)(high:k+1≤T)(lo:T≤u+k)(hi:u≤T+k):
    ∃p:V k,tip nextT T p=u:=by
  induction k generalizing T u with
  | zero=>refine ⟨.root,?_⟩;change T=u;omega
  | succ k ih=>
    by_cases eq:T=u
    · exact ⟨.root,eq⟩
    by_cases up:T<u
    · have t:nextT T true=T+1:=by simp [nextT,ShellRates.next,Nat.max_eq_right (show 2≤T+1 by omega)]
      obtain ⟨p,e⟩:=ih (T+1) u (by omega) (by omega) (by omega)
      exact ⟨.child true p,by change tip nextT (nextT T true) p=u;rw [t,e]⟩
    · have t:nextT T false=T-1:=by simp [nextT,ShellRates.next,Nat.max_eq_right (show 2≤T+1 by omega)]
      obtain ⟨p,e⟩:=ih (T-1) u (by omega) (by omega) (by omega)
      exact ⟨.child false p,by change tip nextT (nextT T false) p=u;rw [t,e]⟩

theorem near_site {J:RatLift R}(Q:Roots J)(k T u:Nat)(high:k+1≤T)(lo:T≤u+k)(hi:u≤T+k):
    let d:=casScaled Q T u;let e:=variation (R:=R) k T
    0≤d ∧ 1-e≤d ∧ d≤1+e ∧ wtScaled Q T u true+wtScaled Q T u false=d^2 ∧
    -3*e≤d^2-1 ∧ d^2-1≤3*e ∧ d^2≤4:=by
  obtain ⟨p,h⟩:=can_reach k T u high lo hi
  have v:=actual_window Q k T high p;simpa only [h] using v

theorem near_green {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)
    (d k T u:Nat)(high:2*k+1≤T)(left:T≤u+k)(right:u≤T+k):
    let h:=(v⁻¹-v)⁻¹;let e:=variation (R:=R) (2*k) T
    N.norm (greenScaled L Q T g g (v⁻¹-v) (d+k) u-branch L v)≤2*h^2*(G*e+3*e*h)+2*h*(4*h^2)^k:=by
  let y:=v⁻¹-v;let h:=y⁻¹;let m:=branch L v
  let z:=fun j=>upper L (g-g*casScaled Q T j) y;let w:=wtScaled Q T
  let e:=variation (R:=R) (2*k) T;let A:=greenScaled L Q T g g y
  obtain ⟨yp,freq,sol,mc⟩:=branch_value L N embed v vp small
  have wn(j:Nat)(b:Bool):0≤w j b:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have cap(j a):N.norm (A j a)≤h:=scaled_cap L N nextT _ w _ yp wn coords j a
  have rw' (n j):(z j-(kw L w j true*A n (nextT j true)+kw L w j false*A n (nextT j false)))*A (n+1) j=1:=
    schur_unit L nextT (fun j=>g-g*casScaled Q T j) w y yp wn (n+1) j
  have ep:0≤e:=(variation_size Q (2*k) T high).1
  have gp:0≤G:=by grind
  have qpos:0≤4*h^2:=by have sq:0≤h^2:=OrderedRing.sq_nonneg;grind
  have local'(p:V k):
      let a:=tip nextT u p
      N.norm (upper L 0 y-z a)≤G*e ∧ N.norm (kw L w a true+kw L w a false-1)≤3*e ∧
        N.norm (kw L w a true)+N.norm (kw L w a false)≤4:=by
    let a:=tip nextT u p;let d:=casScaled Q T a
    have drift:=spin_drift k u (by omega) p
    obtain ⟨_,de,ed,sum,lo,hi,c⟩:=near_site Q (2*k) T a high (by dsimp only [a];omega) (by dsimp only [a];omega)
    change 1-e≤d at de;change d≤1+e at ed
    have diff:upper L 0 y-z a=L.f (g*(d-1)):=by
      dsimp only [z,upper,d];simp only [L.zero,L.sub,L.mul,L.one];grind
    have bd:-G*e≤g*(d-1) ∧ g*(d-1)≤G*e:=by
      by_cases p:0≤g
      · have x:=OrderedRing.mul_le_mul_of_nonneg_left (show -e≤d-1 by grind) p
        have r:=OrderedRing.mul_le_mul_of_nonneg_left (show d-1≤e by grind) p
        have n:=OrderedRing.mul_le_mul_of_nonneg_right hg.2 ep;constructor <;>grind
      · have np:0≤ -g:=by grind
        have x:=OrderedRing.mul_le_mul_of_nonneg_left (show -e≤d-1 by grind) np
        have r:=OrderedRing.mul_le_mul_of_nonneg_left (show d-1≤e by grind) np
        have n:=OrderedRing.mul_le_mul_of_nonneg_right hg.1 ep;constructor <;>grind
    change _ ∧ N.norm (L.f (w a true)+L.f (w a false)-1)≤3*e ∧ N.norm (L.f (w a true))+N.norm (L.f (w a false))≤4
    rw [diff,←L.add,←L.one,←L.sub,embed _ (wn _ true),embed _ (wn _ false)]
    change w a true+w a false=d^2 at sum
    rw [sum];exact ⟨lift_interval L N embed _ _ (by grind) bd.2,lift_interval L N embed _ _ (by grind) hi,c⟩
  have step:=ball N nextT z (kw L w) A (upper L 0 y) m h (G*e) (3*e) 4 (4*h^2) rw' sol cap mc
    (OrderedRing.mul_nonneg gp ep) (by grind) (by grind) qpos (by dsimp [h,y];grind) (by grind) k d u local'
  change N.norm (A (d+k) u-m)≤2*h^2*(G*e+3*e*h)+2*h*(4*h^2)^k;grind
#print axioms near_green
end LQG.Canonical.BulkSpin
