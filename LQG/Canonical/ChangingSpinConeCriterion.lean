import LQG.Canonical.ChangingSpinMagneticGauge
/-! Necessity of a strictly positive incoming budget at every physical
spin, INCLUDING the critical semidefinite case: fix a parent coordinate
and allow it to cancel a nonzero child amplitude. Unlike a spin
compression, the trial may be an arbitrary function on the entire
ordered descendant cone. -/
namespace LQG.Canonical.ConeCriterion
open Lean.Grind Std ConePencil ConeHP SpinForm BareEdge
variable {R:Type}[Field R]
def graft (b:Bool)(x:R)(f:V n→R):V (n+1)→R
  | .root=>x | .child k q=>if k=b then f q else 0
theorem graft_formula [LE R] {J:RatLift R} (Q:Roots J)(g:R)(n t:Nat)(b:Bool)(x:R)(f:V n→R):
    eng Q g (n+1) t (graft b x f)=
    g*onSite Q t*x^2+2*x*signed Q t b*f .root+eng Q g n (nextT t b) f:=by
  cases b <;>simp only [graft,eng,energy,hopping,weighted,ite_true,ite_false,Bool.false_eq_true,
    Bool.true_eq_false,zerosW,zerosH] <;>grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def conePos {J:RatLift R}(Q:Roots J)(g:R)(t:Nat):Prop:=∀n (f:V n→R),0≤eng Q g n t f
theorem descend {J:RatLift R}(Q:Roots J)(g:R)(t:Nat)(b:Bool)(p:conePos Q g t):
    conePos Q g (nextT t b):=by
  intro n f;have h:=p (n+1) (graft b 0 f);rw [graft_formula] at h;grind
private theorem step(k:Nat):nextT (k+2) true=k+3:=by
  unfold nextT ShellRates.next;simp
theorem all_cones {J:RatLift R}(Q:Roots J)(g:R)(p:conePos Q g 0)(t:Nat):conePos Q g t:=by
  have all(k:Nat):conePos Q g (k+2):=by
    induction k with
    | zero=>exact descend Q g 0 true p
    | succ k ih=>
      have v:=descend Q g (k+2) true ih
      rwa [step] at v
  cases t with
  | zero=>exact p
  | succ t=>cases t with
    | zero=>exact descend Q g 2 false (all 0)
    | succ t=>exact all t

def parentEdge : Nat→Nat×Bool
  | 0=>(0,false) | 1=>(2,false) | 2=>(0,true) | n+3=>(n+2,true)
theorem parent_hits(t:Nat):nextT (parentEdge t).1 (parentEdge t).2=t:=by
  cases t with
  | zero=>rfl
  | succ t=>cases t with
    | zero=>rfl
    | succ t=>cases t with | zero=>rfl | succ k=>exact step k

theorem site_positive {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g)(t:Nat):0<g*onSite Q t:=by
  have l:0<((t+1:Nat):Rat)/2:=by
    have h:0<((t+1:Nat):Rat):=Rat.natCast_pos.mpr (by omega);grind
  exact OrderedRing.mul_pos hg (Std.lt_of_lt_of_le (J_mul_pos J _ l) (on_bounds Q (t+1)).1)
theorem signed_ne {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):signed Q t b≠0:=by
  have pos:=edge_pos Q t b;have v:=edge_gauge Q t b;intro e;rw [e,Semiring.zero_mul] at v;grind
theorem inv_pos(x:R)(p:0<x):0<x⁻¹:=by
  have c:=Field.mul_inv_cancel (Preorder.ne_of_gt p)
  apply Classical.byContradiction;intro no
  have n:=OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0≤ -x⁻¹ by grind);grind
def incomingPrice {J:RatLift R}(Q:Roots J)(g:R)(t:Nat):R:=
  (signed Q (parentEdge t).1 (parentEdge t).2)^2*(g*onSite Q (parentEdge t).1)⁻¹
theorem price_pos {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g)(t:Nat):
    0<incomingPrice Q g t:=OrderedRing.mul_pos (OrderedRing.sq_pos (signed_ne Q _ _))
      (inv_pos _ (site_positive Q g hg _))

theorem pinned_lower {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g)(p:conePos Q g 0)
    (n t:Nat)(f:V n→R):incomingPrice Q g t*(f .root)^2≤eng Q g n t f:=by
  let a:=signed Q (parentEdge t).1 (parentEdge t).2
  let d:=g*onSite Q (parentEdge t).1
  have dp:0<d:=site_positive Q g hg _
  have id:=Field.mul_inv_cancel (Preorder.ne_of_gt dp)
  have u:=all_cones Q g p (parentEdge t).1 (n+1) (graft (parentEdge t).2 (-(a*f .root*d⁻¹)) f)
  rw [graft_formula,parent_hits] at u
  change 0≤d*(-(a*f .root*d⁻¹))^2+2*(-(a*f .root*d⁻¹))*a*f .root+eng Q g n t f at u
  have c:=congrArg (fun s:R=>a^2*(f .root)^2*d⁻¹*s) id
  change a^2*d⁻¹*(f .root)^2≤eng Q g n t f;grind
#print axioms all_cones
#print axioms pinned_lower
end LQG.Canonical.ConeCriterion
