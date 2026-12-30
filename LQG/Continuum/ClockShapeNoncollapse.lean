import LQG.Continuum.ClockReferenceBoxModulus
/-! Propagation of non-collapse across real physical box shapes. For
a common subprobability anchor trace at N, a further measurement n
steps away controls BELOW EVERY multiple of that distance:
Z(N+j n) >= Z(N+n)^j. No finite-rank lower bound is needed.
This is the relevant Jensen inequality for actual transfer levels;
it does not follow merely from coordinatewise monotonicity. -/
namespace LQG.Continuum.ClockShapeGrowth
open Std Lean.Grind SpectralTail
attribute [local instance] Semiring.natCast
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def slack (n:Nat)(x a:R):R:=x^(n+1)+(n:R)*a^(n+1)-((n:R)+1)*a^n*x
private theorem pospow {x:R}(p:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n h=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg h p
theorem tangent (n:Nat){x a:R}(xp:0≤x)(ap:0≤a):0≤slack n x a:=by
 induction n with
 | zero=>simp only [slack,Semiring.natCast_zero,Nat.zero_add,Semiring.pow_one,Semiring.pow_zero];grind
 | succ n ih=>
   have ident:slack (n+1) x a=x*slack n x a+((n:R)+1)*a^n*(x-a)^2:=by
     unfold slack
     simp only [Semiring.natCast_succ,Semiring.pow_succ];grind
   have k:0≤(n:R)+1:=by
     have :=OrderedRing.natCast_nonneg (R:=R) (a:=n);have :=OrderedRing.zero_le_one (R:=R);grind
   have aa:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg k (pospow ap n))
               (show 0≤(x-a)^2 from OrderedRing.sq_nonneg)
   have xx:=OrderedRing.mul_nonneg xp ih
   rw [ident];grind
private theorem nested (x:R)(p q:Nat):(x^p)^q=x^(p*q):=by
 induction q with
 | zero=>simp only [Nat.mul_zero,Semiring.pow_zero]
 | succ q h=>rw [Semiring.pow_succ,h,Nat.mul_succ,Semiring.pow_add]
private theorem measure_tangent (L:List R)(P:∀x∈L,0≤x)(a:R)(ap:0≤a)(N u n:Nat):
 0≤totalPower (N+u*(n+1)) L+(n:R)*a^(n+1)*totalPower N L-
 ((n:R)+1)*a^n*totalPower (N+u) L:=by
 induction L with
 | nil=>simp only [totalPower];grind
 | cons x l ih=>
   have prev:=ih (fun z e=>P z (by simp [e]))
   have p:=P x (by simp)
   have b:=OrderedRing.mul_nonneg (pospow p N) (tangent n (pospow p u) ap)
   have pure:x^N*slack n (x^u) a=x^(N+u*(n+1))+(n:R)*a^(n+1)*x^N-((n:R)+1)*a^n*x^(N+u):=by
     unfold slack
     rw [nested x u (n+1),Semiring.pow_add x N (u*(n+1)),Semiring.pow_add x N u]
     grind
   rw [pure] at b
   simp only [totalPower];grind
private theorem sumpos (L:List R)(P:∀x∈L,0≤x)(n:Nat):0≤totalPower n L:=by
 induction L with
 | nil=>simp only [totalPower];grind
 | cons x l ih=>have a:=ih (fun z e=>P z (by simp [e]));have b:=pospow (P x (by simp)) n
                simp only [totalPower];grind
/-- The strict cutoff-independent lower bound is very different from
an extensive-dimensional power-mean estimate. -/
theorem noncollapse (L:List R)(P:∀x∈L,0≤x)(N u n:Nat)(cap:totalPower N L≤1):
 (totalPower (N+u) L)^(n+1)≤totalPower (N+u*(n+1)) L:=by
 let a:=totalPower (N+u) L
 have ap:0≤a:=sumpos L P _
 have h:=measure_tangent L P a ap N u n
 have f:=OrderedRing.mul_le_mul_of_nonneg_left cap
   (OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R:=R) (a:=n)) (pospow ap (n+1)))
 change 0≤totalPower (N+u*(n+1)) L+(n:R)*a^(n+1)*totalPower N L-((n:R)+1)*a^n*a at h
 change a^(n+1)≤_
 rw [Semiring.pow_succ a] at f h ⊢;grind
#print axioms tangent
#print axioms noncollapse
end LQG.Continuum.ClockShapeGrowth
