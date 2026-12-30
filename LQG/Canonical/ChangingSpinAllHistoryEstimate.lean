import LQG.Canonical.ChangingSpinOrderedTrace
/-! Quantitative local universality in ALL graph histories. For each
word ending at high spin, arbitrarily many earlier loops, visits to
the j=1/2 wall, and earlier spins even larger than the terminal spin
are allowed. Only the terminal spin and number of spare cutoff
generations enter the bound. -/
namespace LQG.Canonical.OrderedTrace
open Lean.Grind Std ConeHP ConePencil AllWordGreen FullTrace SpinForm BulkSpin WordWard
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
theorem all_estimate {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)(star:Adj L N)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (ConeHP.value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(σ:Nat→Bool)(i d k:Nat)(outer:4*k+1≤tipAt σ i):
    let T:=tipAt σ i;let y:=v⁻¹-v;let h:=y⁻¹;let q:=4*h^2;let e:=variation (R:=R) (4*k) T
    let F:=2*h^2*(G*e+3*e*h)+2*h*q^(2*k)
    N.norm (full L Q g g y σ i (d+2*k)-interior L v)≤
      2*((1+8*h^2)*F+(13*e)*h^3)+2*h*q^k:=by
  let T:=tipAt σ i;let y:=v⁻¹-v;let h:=y⁻¹;let q:=4*h^2
  let e:=variation (R:=R) (4*k) T;let m:=branch L v;let U:=interior L v
  let M:=greenScaled L Q T g g y;let a:=hopScaled L Q T;let D:=d+2*k+i
  let P:=value σ a M D;let c:=2*h^2*(G*e+3*e*h)+2*h*q^(2*k)
  let R0:=(1+8*h^2)*c+13*e*h^3;let j₀:=i-k
  have sizeT:T≤2*i:=root_distance σ i
  change 4*k+1≤T at outer
  obtain ⟨yp,freq,_,mc⟩:=branch_value L N embed v vp small
  obtain ⟨sta,uc⟩:=interior_value L N embed v vp small
  have h0:0≤h:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have hs:0≤h^2:=OrderedRing.sq_nonneg
  have q0:0≤q:=by dsimp only [q];grind
  have qcap:q*2≤1:=by dsimp only [q,h,y];grind
  have qp(n:Nat):0≤q^n:=by induction n with | zero=>rw [Semiring.pow_zero];grind | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih q0
  have en:0≤e:=(variation_size Q (4*k) T outer).1
  have gp:0≤G:=by grind
  have c0:0≤c:=by
    have a:=OrderedRing.mul_nonneg gp en;have b:=OrderedRing.mul_nonneg en h0
    have b:=OrderedRing.mul_nonneg hs (show 0≤G*e+3*e*h by grind)
    have z:=OrderedRing.mul_nonneg h0 (qp (2*k));dsimp only [c];grind
  have r0:0≤R0:=by
    have p:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) c0
    have u:=OrderedRing.mul_nonneg hs h0;have s:=OrderedRing.mul_nonneg en u;dsimp only [R0];grind
  have start:j₀+k=i:=by dsimp only [j₀];omega
  have err0:N.norm (P j₀-U)≤2*h:=by
    have n:=prefix_cap L N Q star embed σ T D j₀ (by dsimp only [D,j₀];omega) g g y yp
    have b:=abs_sub N (P j₀) U
    change N.norm (P j₀)≤h at n;change N.norm U≤h at uc;grind
  have step(j:Nat)(lj:j₀≤j)(rj:j<j₀+k):
      N.norm (P (j+1)-U)≤R0+q*N.norm (P j-U):=by
    let u:=tipAt σ (j+1);let n:=D-(j+1);let w:=wtScaled Q T (tipAt σ j) (σ j)
    have here:=drift_between σ (j+1) i (by omega)
    have before:=drift_between σ j i (by omega)
    change T≤u+2*(i-(j+1)) ∧ u≤T+2*(i-(j+1)) at here
    change T≤tipAt σ j+2*(i-j) ∧ tipAt σ j≤T+2*(i-j) at before
    have nd:2*k≤n:=by dsimp only [n,D];omega
    have widths:2*(2*k)=4*k:=by omega
    have fc:=near_green L N Q embed coords g G v hg vp small (n-2*k) (2*k) T u (by omega) (by omega) (by omega)
    rw [show n-2*k+2*k=n by omega,widths] at fc
    change N.norm (M n u-m)≤c at fc
    have fcap:N.norm (M n u)≤h:=scaled_cap L N nextT _ (wtScaled Q T) y yp
      (fun _ _=>OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg) coords n u
    obtain ⟨edl,edr,w0,w4⟩:=weight_near Q (4*k) T (tipAt σ j) outer (by omega) (by omega) (σ j)
    change -13*e≤2*w-1 at edl;change 2*w-1≤13*e at edr
    have b2:2*half R=1:=Field.mul_inv_cancel (show (2:R)≠0 by grind)
    have ew:N.norm (L.f w-L.f (half R))≤13*e:=by rw [←L.sub];exact lift_interval L N embed _ _ (by grind) (by grind)
    have wc:N.norm (L.f w)≤4:=by rw [embed _ w0];exact w4
    have prop:=attach_bound N (M n u) m (L.f w) (L.f (half R)) (P j) U h c (13*e) fcap mc uc wc fc ew sta
    change N.norm (update (a (tipAt σ j) (σ j)) (M n u) (P j)-U)≤_
    rw [update,hop_sq];exact prop
  have cmp:=march (fun j=>N.norm (P j-U)) R0 q (2*h) r0 q0 qcap j₀ k err0 step
  rw [start] at cmp
  dsimp only [full];rw [path_entry];exact cmp
#print axioms all_estimate
end LQG.Canonical.OrderedTrace
