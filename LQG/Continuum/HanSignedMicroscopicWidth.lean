import LQG.Continuum.HanAngularPivotForest
import LQG.Continuum.HanSharpBoostTreePacking
/-! The local width statement concerns the original SIGNED marginal,
not a fake product probability. These identities are the nontrivial
physical dictionary: a true compressed fundamental word near a center
plus small bare boosts imply the genuine compact link Wilson holonomy
near the SAME center, at squared-distance order, not square-root order. -/
namespace LQG.Continuum.SignedWidth
open Lean.Grind Std AngularPivot
variable {R:Type}[CommRing R]
def ns (z:Z R):R:=z.re^2+z.im^2
def hs (m:M R):R:=ns m.a+ns m.b+ns m.c+ns m.d
def diff (u v:Z R):Z R:=⟨u.re-v.re,u.im-v.im⟩
def gap (u v:M R):R:=hs ⟨diff u.a v.a,diff u.b v.b,diff u.c v.c,diff u.d v.d⟩
def central (s:R):M R:=⟨⟨s,0⟩,⟨0,0⟩,⟨0,0⟩,⟨s,0⟩⟩
theorem real_trace_star (m:M R)(s:R)(sign:s^2=1):
 gap (central s) m = 2+hs m-2*s*(m.a.re+m.d.re):=by
 simp only [gap,central,diff,hs,ns];grind
theorem unitary_two (x y z w:R)(unit:x^2+y^2+z^2+w^2=1):hs (su x y z w)=2:=by
 unfold hs ns su;grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem squared_triangle (a b c:R):(a-c)^2≤2*((a-b)^2+(b-c)^2):=by
 have P:0≤(a-2*b+c)^2:=OrderedRing.sq_nonneg;grind
theorem gap_triangle (u v w:M R):gap u w ≤ 2*(gap u v +gap v w):=by
 have A:=squared_triangle u.a.re v.a.re w.a.re;have B:=squared_triangle u.a.im v.a.im w.a.im
 have C:=squared_triangle u.b.re v.b.re w.b.re;have D:=squared_triangle u.b.im v.b.im w.b.im
 have E:=squared_triangle u.c.re v.c.re w.c.re;have F:=squared_triangle u.c.im v.c.im w.c.im
 have G:=squared_triangle u.d.re v.d.re w.d.re;have H:=squared_triangle u.d.im v.d.im w.d.im
 simp only [gap,hs,ns,diff];grind
/-- τ is signed and σ chooses its nearer center. For an actual compact
word U and contracted boosted word M, the loss in the real compact
trace against σ is bounded by the boosted trace loss PLUS SQUARED
operator error. This is what preserves the 1/m readout rate. -/
theorem transfer_to_link (m u:M R)(s tau chi:R)(sign:s^2=1)(con:hs m≤2)(compact:hs u=2)
 (z:2*tau=m.a.re+m.d.re)(w:2*chi=u.a.re+u.d.re):
 4*(1-s*chi)≤8*(1-s*tau)+2*gap m u:=by
 have T:=gap_triangle (central s) m u
 rw [real_trace_star m s sign,real_trace_star u s sign,←z,←w,compact] at T
 grind
/-- The worst-case effective squared-distance inequality for this fixed
eight-slot graph needs only 2-hop comparisons. For opposite endpoints
take all six two-hop paths. For adjacent ones take the direct path and
the four two-hop paths (a spare 3-hop path is available but unneeded).
The printed sets contain ACTUAL disjoint physical corner edges. -/
def paths (op:Bool):List (List Nat):=if op then
 [[0,2,1],[0,3,1],[0,4,1],[0,5,1],[0,6,1],[0,7,1]]
 else [[0,2],[0,4,2],[0,5,2],[0,6,2],[0,7,2]]
theorem real_routes:∀op:Bool,
 ((paths op).flatMap BoostPacking.route).all BoostPacking.legit=true ∧
 (((paths op).flatMap BoostPacking.route).map BoostPacking.und).Nodup ∧
 (paths op).all (fun p=>p.head?==some 0 && p.getLast?==some (if op then 1 else 2))=true ∧
 ((paths op).filter (fun p=>p.length==3)).length=(if op then 6 else 4) ∧
 ((paths op).filter (fun p=>p.length==2)).length=(if op then 0 else 1):=by decide +kernel
theorem two_hop_energy (a b d:R)(dp:0≤d)(sub:d≤a+b):d^2≤2*(a^2+b^2):=by
 have A:=OrderedRing.mul_nonneg (show 0≤a+b-d by grind) (show 0≤a+b+d by grind)
 have B:0≤(a-b)^2:=OrderedRing.sq_nonneg;grind
theorem worst_pair {d d₁ d₂ d₃ d₄ d₅ d₆:R}
 (h₁:d^2≤2*d₁)(h₂:d^2≤2*d₂)(h₃:d^2≤2*d₃)(h₄:d^2≤2*d₄)(h₅:d^2≤2*d₅)(h₆:d^2≤2*d₆):
 3*d^2≤d₁+d₂+d₃+d₄+d₅+d₆:=by grind
theorem adjacent_pair {d d₁ d₂ d₃ d₄ d₅:R}
 (h₁:d^2≤d₁)(h₂:d^2≤2*d₂)(h₃:d^2≤2*d₃)(h₄:d^2≤2*d₄)(h₅:d^2≤2*d₅):
 3*d^2≤d₁+d₂+d₃+d₄+d₅:=by grind
#print axioms transfer_to_link
#print axioms real_routes
#print axioms two_hop_energy
end LQG.Continuum.SignedWidth
