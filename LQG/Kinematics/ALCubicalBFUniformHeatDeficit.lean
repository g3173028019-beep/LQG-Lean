import LQG.Kinematics.ALGenusTwoDehnTwist
import LQG.Kinematics.ALRadialPulseAllSpins
/-! Uniform (including near identity) heat-character deficit. It is
not enough to truncate a heat kernel with an O(e^{-2s}) additive
error at every time slab: many slabs can amplify that bound. The
exact Wilson character loss instead has a uniform common factor
1−cos(γ), with cubic-in-spin bound from true SU₂ torus weights. -/
namespace LQG.Kinematics.CubicalHeat
open Lean.Grind
open LQG.Kinematics.GenusTwoTwist (P pow sum sq fejer unit_power prod plus root)
open LQG.Kinematics.RadialPulse (chi)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def count:Nat→R | 0=>0 | n+1=>count n+1
private theorem pos (n:Nat):0≤(count n:R):=by
 induction n with | zero=>dsimp [count];grind | succ n ih=>dsimp [count];grind
private theorem square (x:R):0≤x^2:=by
 by_cases h:0≤x
 · have a:=OrderedRing.mul_nonneg h h;grind
 · have a:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind
def dot (p q:P R):R:=p.x*q.x+p.y*q.y
private theorem cauchy (p q:P R):(dot p q)^2≤sq p*sq q:=by
 have e:=square (p.x*q.y-p.y*q.x);dsimp [dot,sq];grind
theorem geometric_bound (p:P R)(unit:sq p=1)(n:Nat):sq (sum p n)≤(count n:R)^2:=by
 induction n with
 | zero=>dsimp [sum,sq,count];grind
 | succ n ih=>
  have h:=unit_power p unit n;have b:=cauchy (sum p n) (pow p n)
  have a:=pos (R:=R) n
  have le:dot (sum p n) (pow p n)≤count n:=by
   apply Classical.byContradiction;intro bad
   have z:=OrderedRing.mul_pos (show 0<dot (sum p n) (pow p n)-count n by grind)
     (show 0<dot (sum p n) (pow p n)+count n by grind)
   grind
  dsimp only [sum,count,plus,sq,dot] at *;grind
theorem unit_real (p:P R)(unit:sq p=1):p.x≤1:=by
 have y:=square p.y
 dsimp [sq] at unit
 apply Classical.byContradiction;intro no
 have e:=OrderedRing.mul_pos (show 0<p.x-1 by grind) (show 0<p.x+1 by grind)
 grind
theorem single (p:P R)(unit:sq p=1)(n:Nat):
 0≤1-(pow p n).x ∧ 1-(pow p n).x≤(count n:R)^2*(1-p.x):=by
 have f:=fejer p unit n;have b:=geometric_bound p unit n
 have e:=unit_real (pow p n) (unit_power p unit n)
 have a:=unit_real p unit
 have z:=OrderedRing.mul_nonneg (show 0≤(count n:R)^2-sq (sum p n) by grind) (show 0≤1-p.x by grind)
 grind
theorem re_step (p:P R)(unit:sq p=1)(n:Nat):
 (pow p (n+2)).x=2*p.x*(pow p (n+1)).x-(pow p n).x:=by
 have e:=congrArg (fun v:R=>v*(pow p n).x) unit
 dsimp [pow,prod,sq] at *;grind
theorem weights (p:P R)(unit:sq p=1)(n:Nat):
 chi (2*p.x) (n+2)-chi (2*p.x) n=2*(pow p (n+2)).x:=by
 match n with
 | 0=>dsimp [chi,pow,prod];dsimp [sq] at unit;grind
 | 1=>
  have h:=re_step p unit 1;have e:=re_step p unit 0
  dsimp [chi] at *;dsimp [pow,prod] at *;dsimp [sq] at unit;grind
 | n+2=>
  have w:=weights p unit n;have t:=weights p unit (n+1)
  have c:=re_step p unit (n+2)
  have eq:n+2+1=n+1+2:=by omega
  rw [eq] at c
  rw [show chi (2*p.x) (n+2+2)=2*p.x*chi (2*p.x) (n+2+1)-chi (2*p.x) (n+2) from rfl]
  rw [eq]
  have lo:chi (2*p.x) (n+2)=2*p.x*chi (2*p.x) (n+1)-chi (2*p.x) n:=rfl
  grind
def moments:Nat→R | 0=>0 | 1=>2 | n+2=>moments n+2*(count (n+2):R)^2
theorem moment3 (n:Nat):3*(moments n:R)=count n*(count n+1)*(count n+2):=by
 match n with
 | 0=>dsimp [moments,count];grind
 | 1=>dsimp [moments,count];grind
 | n+2=>have z:=moment3 n;dsimp only [moments,count];grind
theorem full (p:P R)(unit:sq p=1)(n:Nat):
 0≤count n+1-chi (2*p.x) n ∧
 count n+1-chi (2*p.x) n≤(moments n:R)*(1-p.x):=by
 match n with
 | 0=>dsimp [count,moments,chi];grind
 | 1=>dsimp [count,moments,chi];have b:=unit_real p unit;grind
 | n+2=>
   have ih:=full p unit n;have v:=single p unit (n+2)
   have w:=weights p unit n
   dsimp only [moments,count] at *
   grind
#print axioms geometric_bound
#print axioms weights
#print axioms moment3
#print axioms full
end LQG.Kinematics.CubicalHeat
