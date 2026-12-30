import LQG.Kinematics.PolymerRegularCoherenceVariance
/-! One explicit sequence of real experimental settings. At n samples its
vacuum success probability is 1/n; at every regular scalar law of finite
second moment M the missed probability is bounded by M/(3n), with the
finite-n correction given below. -/
namespace LQG.Kinematics.Polymer.Detector
open Lean.Grind Matter.Detours.Rig Window
variable {R:Type} [CommRing R]
def power (r:R):Nat→R | 0=>1 | n+1=>power r n*r
def halving (r:R):Nat→List R | 0=>[] | n+1=>power r (n+1)::halving r n
theorem length_menu (r:R)(n:Nat):(halving r n).length=n:=by
 induction n with | zero=>rfl | succ n ih=>simp [halving,ih]
theorem moments (r:R)(half:2*r=1)(n:Nat):
 first (halving r n)=1-power r n ∧ 3*second (halving r n)=1-power r n*power r n:=by
 induction n with
 | zero=>dsimp [first,second,halving,power,fold];grind
 | succ n ih=>
   change power r n*r+first (halving r n)=1-power r n*r ∧
      3*((power r n*r)*(power r n*r)+second (halving r n))=1-(power r n*r)*(power r n*r)
   obtain ⟨h1,h2⟩:=ih
   have fourth:4*(r*r)=1:=by grind
   constructor <;> grind
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem power_pos (r:R)(a:0<r)(n:Nat):0<power r n:=by
 induction n with
 | zero=>dsimp [power];grind
 | succ n ih=>exact OrderedRing.mul_pos ih a
theorem strictly (r:R)(a:0<r)(b:r<1)(n:Nat):power r (n+1)<power r n:=by
 have h:=OrderedRing.mul_pos (power_pos r a n) (show 0<1-r by grind);dsimp [power];grind
theorem below (r:R)(a:0<r)(b:r<1)(n:Nat):∀x∈halving r n,power r (n+1)<x:=by
 induction n with
 | zero=>simp [halving]
 | succ n ih=>intro x hx;rcases List.mem_cons.mp hx with h|h
              · rw [h];exact strictly r a b (n+1)
              · have e:=strictly r a b (n+1);have f:=ih x h;grind
theorem distinct (r:R)(a:0<r)(b:r<1)(n:Nat):(halving r n).Nodup:=by
 induction n with
 | zero=>simp [halving]
 | succ n ih=>apply List.nodup_cons.mpr;refine ⟨?_,ih⟩
              intro h;have e:=below r a b n _ h;grind
theorem dyadic_regular (r:R)(h:2*r=1)(N:Nat)(M:R)(coh:R→R→R)
 (loc:∀x∈halving r N,∀y∈halving r N,2*(1-coh x y)≤M*((x-y)*(x-y))):
 3*(val N*val N-pairs (halving r N) coh)≤
 M*(val N*(1-power r N*power r N)-3*(1-power r N)*(1-power r N)):=by
 have B:=regular_bound (halving r N) M coh loc
 rw [length_menu,(moments r h N).1] at B
 have Q:val N*(1-power r N*power r N)=3*(val N*second (halving r N)):=by
   rw [←(moments r h N).2];grind
 rw [Q];grind
#print axioms moments
#print axioms distinct
#print axioms dyadic_regular
end LQG.Kinematics.Polymer.Detector
