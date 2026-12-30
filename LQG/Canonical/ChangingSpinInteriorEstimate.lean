import LQG.Canonical.ChangingSpinRaisingTrace
import LQG.Canonical.ChangingSpinBulkLimit
/-! High-spin interior diagonal of the true original finite graph
operator along the strictly raising ray. All side branches are present;
radii beyond the displayed window are arbitrary. Unlike the forward
semicircle, the limit is m/(1−m²/2), due to the incoming edge. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP SpinForm ConePencil FullTrace AllWordGreen
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
theorem march(V:Nat→R)(r q M:R)(rp:0≤r)(qp:0≤q)(hc:q*2≤1)(start k:Nat)
    (base:V start≤M)(step:∀j:Nat,start≤j→j<start+k→V (j+1)≤r+q*V j):
    V (start+k)≤2*r+M*q^k:=by
  induction k with
  | zero=>simp only [Nat.add_zero,Semiring.pow_zero,Semiring.mul_one];grind
  | succ k ih=>
    have earlier:=ih (fun j l u=>step j l (by omega))
    have next:=step (start+k) (by omega) (by omega)
    have m:=OrderedRing.mul_le_mul_of_nonneg_left earlier qp
    have d:=OrderedRing.mul_le_mul_of_nonneg_right hc rp
    rw [Semiring.pow_succ];grind
noncomputable def actualRay {J:RatLift R}(L:Lift R K)(Q:Roots J)(g x y:R)(i spare:Nat):K:=
  let T:=rayT i
  entry nextT (hopScaled L Q T) (greenScaled L Q T g x y) (spare+i) 0 (rayPoint spare i) (rayPoint spare i)

theorem interior_estimate {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(i d k:Nat)(outer:2*k+1≤i):
    let T:=rayT i;let y:=v⁻¹-v;let h:=y⁻¹;let q:=4*h^2;let e:=variation (R:=R) (2*k) T
    let F:=2*h^2*(G*e+3*e*h)+2*h*q^k
    N.norm (actualRay L Q g g y i (d+k)-interior L v)≤
      2*((1+8*h^2)*F+(7*e)*h^3)+3*h*q^k:=by
  let T:=rayT i;let y:=v⁻¹-v;let h:=y⁻¹;let q:=4*h^2
  let e:=variation (R:=R) (2*k) T;let m:=branch L v;let U:=interior L v
  let M:=greenScaled L Q T g g y;let a:=hopScaled L Q T;let D:=d+k+i
  let P:=rayValue a M D;let c:=2*h^2*(G*e+3*e*h)+2*h*q^k
  let R0:=(1+8*h^2)*c+7*e*h^3;let j₀:=i-k
  obtain ⟨yp,freq,_,mc⟩:=branch_value L N embed v vp small
  obtain ⟨sta,uc⟩:=interior_value L N embed v vp small
  have Tdef:T=i+1:=by cases i <;>simp [rayT,T] <;>omega
  have h0:0≤h:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have hs:0≤h^2:=OrderedRing.sq_nonneg
  have q0:0≤q:=by dsimp [q];grind
  have qcap:q*2≤1:=by dsimp only [q,h,y];grind
  have qp(n:Nat):0≤q^n:=by induction n with | zero=>rw [Semiring.pow_zero];grind | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih q0
  have en:0≤e:=(variation_size Q (2*k) T (by omega)).1
  have gp:0≤G:=by grind
  have c0:0≤c:=by
    have a:=OrderedRing.mul_nonneg gp en;have b:=OrderedRing.mul_nonneg en h0
    have b:=OrderedRing.mul_nonneg hs (show 0≤G*e+3*e*h by grind)
    have z:=OrderedRing.mul_nonneg h0 (qp k);dsimp only [c];grind
  have r0:0≤R0:=by
    have p:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) c0
    have u:=OrderedRing.mul_nonneg hs h0;have s:=OrderedRing.mul_nonneg en u;dsimp only [R0];grind
  have err0:N.norm (P j₀-U)≤3*h:=by
    have n:=ray_cap L N Q embed coords T D g y yp freq j₀ (ray_mono j₀ i (by dsimp [j₀];omega))
    have b:=abs_sub N (P j₀) U
    change N.norm (P j₀)≤2*h at n;change N.norm U≤h at uc;grind
  have step(j:Nat)(lj:j₀≤j)(rj:j<j₀+k):
      N.norm (P (j+1)-U)≤R0+q*N.norm (P j-U):=by
    have start:j₀+k=i:=by dsimp only [j₀];omega
    have jp:0<j:=by dsimp only [j₀] at lj;omega
    have sp:rayT j=j+1:=by cases j with | zero=>omega | succ j=>rfl
    have sc:rayT (j+1)=j+2:=rfl
    let u:=rayT (j+1);let n:=D-(j+1)
    have near1:T≤u+k:=by dsimp only [j₀] at lj;dsimp [u];omega
    have near2:u≤T+k:=by dsimp [u];omega
    have nd:k≤n:=by dsimp [n,D];omega
    have fit:n-k+k=n:=by omega
    have fc:=near_green L N Q embed coords g G v hg vp small (n-k) k T u (by omega) near1 near2
    rw [fit] at fc
    change N.norm (M n u-m)≤c at fc
    have fcap:N.norm (M n u)≤h:=scaled_cap L N nextT _ (wtScaled Q T) y yp
      (fun _ _=>OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg) coords n u
    let w:=wtScaled Q T (rayT j) true
    have wp:=global_out Q T (rayT j) (by omega)
    have b2:2*half R=1:=Field.mul_inv_cancel (show (2:R)≠0 by grind)
    have ed:=near_edge Q (2*k) T (rayT j) (by omega) (by dsimp only [j₀] at lj;omega) (by omega)
    change -7*e≤2*w-1 ∧ 2*w-1≤7*e at ed
    have ew:N.norm (L.f w-L.f (half R))≤7*e:=by
      rw [←L.sub];exact lift_interval L N embed _ _ (by grind) (by grind)
    have wc:N.norm (L.f w)≤4:=by rw [embed _ wp.1];exact wp.2
    have prop:=attach_bound N (M n u) m (L.f w) (L.f (half R)) (P j) U h c (7*e) fcap mc uc wc fc ew sta
    change N.norm (update (a (rayT j) true) (M n u) (P j)-U)≤_
    rw [update,hop_sq]
    exact prop
  have cmp:=march (fun j=>N.norm (P j-U)) R0 q (3*h) r0 q0 qcap j₀ k err0 step
  have eq:j₀+k=i:=by dsimp only [j₀];omega
  rw [eq] at cmp
  dsimp only [actualRay];rw [ray_entry];exact cmp
#print axioms interior_estimate
end LQG.Canonical.BulkSpin
