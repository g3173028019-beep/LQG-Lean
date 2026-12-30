import LQG.Canonical.ChangingSpinDualBudget
import LQG.Canonical.ChangingSpinThreshold
/-! A computable dual lower bound and primal upper bound for the same
infinite-graph transition. The dual is rigorous without taking a
continued-fraction limit or using numerical saddle stability: a strictly
negative defect would deplete a finite positive weighted reservoir. -/
namespace LQG.Canonical.ConeCriterion.Dual
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def Dsum {J:RatLift R}(Q:Roots J)(w:Nat→R)(n:Nat):R:=sum (fun i=>w i*onSite Q i) n
def reservoir {J:RatLift R}(Q:Roots J)(g:R)(w:Nat→R)(n k:Nat):R:=sum (fun i=>w i*pivot Q g k i) n
private theorem flow_nn {J:RatLift R}(Q:Roots J)(w:Nat→R)(n j:Nat)(wp:∀i,i<n→0≤w i):0≤flow Q w n j:=by
  apply sum_nn;intro i il
  have a(b:Bool):0≤(if j=nextT i b then (signed Q i b)^2 else (0:R)):=by
    split <;>first | exact OrderedRing.sq_nonneg | exact Std.le_refl _
  exact OrderedRing.mul_nonneg (wp _ il) (by have u:=a true;have d:=a false;unfold K;grind)

theorem drain {J:RatLift R}(Q:Roots J)(g:R)(w b:Nat→R)(n k:Nat)
    (wp:∀i,i<n→0≤w i)(bp:∀i,i<n→0≤b i)(cert:∀i,i<n→(b i)^2≤w i*flow Q w n i)
    (pos:∀k t,0<pivot Q g k t):
    reservoir Q g w n (k+1)≤reservoir Q g w n k-(2*sum b n-g*Dsum Q w n):=by
  let v:=fun i=>(pivot Q g k i)⁻¹
  have vp(i:Nat):0≤v i:=Std.le_of_lt (inv_pos _ (pos k i))
  let cap:=fun i=>w i*sum (fun j=>K Q i j*v j) n
  have left(i:Nat)(il:i<n):w i*pivot Q g (k+1) i+cap i≤g*(w i*onSite Q i):=by
    have cut:=OrderedRing.mul_le_mul_of_nonneg_left (row_cut Q v vp n i) (wp i il)
    dsimp only [pivot,cap,v] at ⊢;dsimp only [v] at cut;grind
  have L:=sum_le _ _ n left
  rw [sum_add,sum_mul] at L
  have bal:sum (fun j=>flow Q w n j*v j) n=sum cap n:=flow_balance Q w v n
  have right(i:Nat)(il:i<n):2*b i≤w i*pivot Q g k i+flow Q w n i*v i:=
    dual_square _ _ _ _ (wp i il) (flow_nn Q w n i wp) (bp i il) (pos k _) (cert i il)
  have U:=sum_le _ _ n right
  rw [sum_mul,sum_add,bal] at U
  dsimp only [reservoir,Dsum];grind

attribute [local instance] Semiring.natCast
theorem dual_necessary {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R)(hg:0<g)(h:conePos Q g 0)
    (w b:Nat→R)(n:Nat)(wp:∀i,i<n→0≤w i)(bp:∀i,i<n→0≤b i)(cert:∀i,i<n→(b i)^2≤w i*flow Q w n i):
    2*sum b n≤g*Dsum Q w n:=by
  let gap:=2*sum b n-g*Dsum Q w n
  let A:=reservoir Q g w n
  have p:= (exact_iff Q g hg).mp h
  have dec(k:Nat):A (k+1)≤A k-gap:=drain Q g w b n k wp bp cert p
  have telescope(k:Nat):A k≤A 0-(k:R)*gap:=by
    induction k with
    | zero=>simp only [Semiring.natCast_zero,Semiring.zero_mul];grind
    | succ k ih=>have d:=dec k;rw [Semiring.natCast_succ];grind
  apply Classical.byContradiction;intro no
  have gp:0<gap:=by dsimp only [gap];grind
  obtain ⟨k,big⟩:=arch (A 0*gap⁻¹)
  have mul:=OrderedRing.mul_lt_mul_of_pos_right big gp
  have st:=Field.inv_mul_cancel (Preorder.ne_of_gt gp)
  have eu:=congrArg (fun t:R=>A 0*t) st
  have nn:0≤A k:=sum_nn _ n (fun i il=>OrderedRing.mul_nonneg (wp i il) (Std.le_of_lt (p k i)))
  have neg:=telescope k;grind

theorem primal_suffices {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g)(a:Nat→R)(pos:∀i,0<a i)
    (budget:∀i,a i+(signed Q i true)^2*(a (nextT i true))⁻¹+
      (signed Q i false)^2*(a (nextT i false))⁻¹≤g*onSite Q i):conePos Q g 0:=by
  have lower(k i:Nat):a i≤pivot Q g k i:=by
    induction k generalizing i with
    | zero=>
      have p(b:Bool):=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=signed Q i b)) (Std.le_of_lt (inv_pos _ (pos (nextT i b))))
      have u:=p true;have d:=p false;have w:=budget i;dsimp only [pivot];grind
    | succ k ih=>
      have e(b:Bool):=OrderedRing.mul_le_mul_of_nonneg_left (inv_anti (pos _) (ih (nextT i b)))
        (OrderedRing.sq_nonneg (a:=signed Q i b))
      have u:=e true;have d:=e false;have w:=budget i;dsimp only [pivot];grind
  exact (exact_iff Q g hg).mpr (fun k i=>Std.lt_of_lt_of_le (pos i) (lower k i))
#print axioms dual_necessary
#print axioms primal_suffices
end LQG.Canonical.ConeCriterion.Dual
