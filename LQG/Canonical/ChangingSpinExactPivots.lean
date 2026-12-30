import LQG.Canonical.ChangingSpinConeCriterion
/-! An exact type-recursion test for positivity of the ORIGINAL
exponentially branching graph, including the critical parameter.
The minimizing signed packet retains all distinct graph words; the
reduction is obtained by varying child amplitudes and is not the
unjustified identification of states with a common spin. -/
namespace LQG.Canonical.ConeCriterion
open Lean.Grind Std ConePencil ConeHP SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def pivot {J:RatLift R}(Q:Roots J)(g:R):Nat→Nat→R
  | 0,t=>g*onSite Q t
  | n+1,t=>g*onSite Q t-(signed Q t true)^2*(pivot Q g n (nextT t true))⁻¹-
    (signed Q t false)^2*(pivot Q g n (nextT t false))⁻¹
def minimizer {J:RatLift R}(Q:Roots J)(g:R):(n t:Nat)→V n→R
  | _,_,.root=>1
  | n+1,t,.child b p=> -(signed Q t b*(pivot Q g n (nextT t b))⁻¹)*minimizer Q g n (nextT t b) p
theorem min_root {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat):minimizer Q g n t .root=1:=by cases n <;>rfl
theorem energy_split {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V (n+1)→R):
    eng Q g (n+1) t f=g*onSite Q t*(f .root)^2+
      2*f .root*(signed Q t true*f (.child true .root)+signed Q t false*f (.child false .root))+
      eng Q g n (nextT t true) (fun p=>f (.child true p))+
      eng Q g n (nextT t false) (fun p=>f (.child false p)):=by
  dsimp only [eng,energy,weighted,hopping];grind
theorem escale {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V n→R)(k:R):
    eng Q g n t (fun p=>k*f p)=k^2*eng Q g n t f:=by
  dsimp only [eng,energy];rw [w_scale,h_scale];grind
private theorem mstep {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)
    (hit:∀b,minimizer Q g n (nextT t b) .root=1 ∧
      eng Q g n (nextT t b) (minimizer Q g n (nextT t b))=pivot Q g n (nextT t b) ∧
      0<pivot Q g n (nextT t b)):
    eng Q g (n+1) t (minimizer Q g (n+1) t)=pivot Q g (n+1) t:=by
  have U:=hit true;have D:=hit false
  let p:=pivot Q g n (nextT t true);let q:=pivot Q g n (nextT t false)
  have r:=Field.mul_inv_cancel (Preorder.ne_of_gt U.2.2)
  have s:=Field.mul_inv_cancel (Preorder.ne_of_gt D.2.2)
  change p*p⁻¹=1 at r;change q*q⁻¹=1 at s
  have u:=congrArg (fun h:R=>(signed Q t true)^2*p⁻¹*h) r
  have d:=congrArg (fun h:R=>(signed Q t false)^2*q⁻¹*h) s
  rw [energy_split]
  simp only [minimizer,min_root,escale,U.2.1,D.2.1,pivot]
  dsimp only [p,q] at u d;grind

/-- Uniformly positive lower pivot bound at fixed spin for all depths;
each pivot is the energy of an explicit root-normalized signed word
packet. This remains true even at the gapless positivity threshold. -/
theorem pcert {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g)(h:conePos Q g 0)(n t:Nat):
    eng Q g n t (minimizer Q g n t)=pivot Q g n t ∧
    incomingPrice Q g t≤pivot Q g n t ∧ 0<pivot Q g n t:=by
  have pr:=price_pos Q g hg t
  have low:=pinned_lower Q g hg h n t (minimizer Q g n t);rw [min_root] at low
  induction n generalizing t with
  | zero=>
    have yes:eng Q g 0 t (minimizer Q g 0 t)=pivot Q g 0 t:=by dsimp only [eng,energy,weighted,hopping,minimizer,pivot];grind
    refine ⟨yes,by grind,by grind⟩
  | succ n ih=>
    have hb(b:Bool):=ih (nextT t b) (price_pos Q g hg _) (by
      have z:=pinned_lower Q g hg h n (nextT t b) (minimizer Q g n (nextT t b))
      rwa [min_root] at z)
    have eq:=mstep Q g n t (fun b=>⟨min_root Q g n _,(hb b).1,(hb b).2.2⟩)
    exact ⟨eq,by grind,by grind⟩

private theorem child_square(a p x y:R)(hp:0<p):
    0≤p*y^2+2*x*a*y+a^2*p⁻¹*x^2:=by
  have sq:0≤(p*y+a*x)^2:=OrderedRing.sq_nonneg
  have k:=Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  have e:=congrArg (fun t:R=>a^2*x^2*t) k
  apply Classical.byContradiction;intro no
  have le:=OrderedRing.mul_lt_mul_of_pos_left (show p*y^2+2*x*a*y+a^2*p⁻¹*x^2<0 by grind) hp;grind
theorem variational {J:RatLift R}(Q:Roots J)(g:R)(p:∀n t,0<pivot Q g n t)(n t:Nat)(f:V n→R):
    pivot Q g n t*(f .root)^2≤eng Q g n t f:=by
  induction n generalizing t with
  | zero=>dsimp only [pivot,eng,energy,weighted,hopping];grind
  | succ n ih=>
    have u:=ih (nextT t true) (fun q=>f (.child true q))
    have d:=ih (nextT t false) (fun q=>f (.child false q))
    have s(b:Bool):=child_square (signed Q t b) (pivot Q g n (nextT t b)) (f .root) (f (.child b .root)) (p n _)
    have a:=s true;have b:=s false;rw [energy_split];dsimp only [pivot];grind
theorem exact_iff {J:RatLift R}(Q:Roots J)(g:R)(hg:0<g):
    conePos Q g 0 ↔ ∀n t,0<pivot Q g n t:=by
  refine ⟨fun h n t=>(pcert Q g hg h n t).2.2,?_⟩
  intro p n f;have lo:=variational Q g p n 0 f
  exact Std.le_trans (OrderedRing.mul_nonneg (Std.le_of_lt (p n 0)) OrderedRing.sq_nonneg) lo

theorem inv_anti {x y:R}(xp:0<x)(xy:x≤y):y⁻¹≤x⁻¹:=by
  have yp:=Std.lt_of_lt_of_le xp xy
  have a:=Field.mul_inv_cancel (Preorder.ne_of_gt xp)
  have b:=Field.mul_inv_cancel (Preorder.ne_of_gt yp)
  have l:=OrderedRing.mul_le_mul_of_nonneg_right xy (Std.le_of_lt (inv_pos _ xp))
  have r:=OrderedRing.mul_le_mul_of_nonneg_right l (Std.le_of_lt (inv_pos _ yp))
  have ca:=congrArg (fun t:R=>t*y⁻¹) a;have cb:=congrArg (fun t:R=>t*x⁻¹) b;grind
theorem pivots_decrease {J:RatLift R}(Q:Roots J)(g:R)(p:∀n t,0<pivot Q g n t)(n t:Nat):
    pivot Q g (n+1) t≤pivot Q g n t:=by
  induction n generalizing t with
  | zero=>
    have a(b:Bool):0≤(signed Q t b)^2*(pivot Q g 0 (nextT t b))⁻¹:=
      OrderedRing.mul_nonneg OrderedRing.sq_nonneg (Std.le_of_lt (inv_pos _ (p 0 _)))
    have u:=a true;have d:=a false;simp only [pivot] at *;grind
  | succ n ih=>
    have a(b:Bool):=OrderedRing.mul_le_mul_of_nonneg_left
      (inv_anti (p (n+1) (nextT t b)) (ih (nextT t b))) (OrderedRing.sq_nonneg (a:=signed Q t b))
    have u:=a true;have d:=a false
    change g*onSite Q t-_^2*(pivot Q g (n+1) (nextT t true))⁻¹-_^2*(pivot Q g (n+1) (nextT t false))⁻¹≤
      g*onSite Q t-_^2*(pivot Q g n (nextT t true))⁻¹-_^2*(pivot Q g n (nextT t false))⁻¹
    grind
#print axioms pcert
#print axioms exact_iff
#print axioms pivots_decrease
end LQG.Canonical.ConeCriterion
