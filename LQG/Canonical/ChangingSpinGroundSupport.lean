import LQG.Canonical.ChangingSpinPositiveInverse
/-! The gauged physical word equations propagate strict positivity on the
entire infinite graph, not merely a fixed spin chain. The conclusion is
for a nonnegative response; nonnegativity for the actual inverse follows
from the finite-section lemma and strong resolvent exhaustion. -/
namespace LQG.Canonical.BareEdge
open Lean.Grind Std ConeHP SpinForm
variable {R:Type} [Field R] [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
abbrev W:=List Bool
def terminal : W→Nat | []=>0 | b::w=>nextT (terminal w) b
def site {J:RatLift R}(Q:Roots J)(g:R)(w:W):R:=2+g*onSite Q (terminal w)
def coef {J:RatLift R}(Q:Roots J)(w:W)(b:Bool):R:=edge Q (terminal w) b
def incoming {J:RatLift R}(Q:Roots J)(u:W→R):W→R
  | []=>0 | b::w=>coef Q w b*u w
def solves {J:RatLift R}(Q:Roots J)(g:R)(f u:W→R):Prop:=
  ∀w,site Q g w*u w=f w+coef Q w true*u (true::w)+coef Q w false*u (false::w)+incoming Q u w
theorem site_pos {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(w:W):0<site Q g w:=by
  have s:0≤onSite Q (terminal w):=Q.nonneg _ (cas_nneg _)
  have b:=OrderedRing.mul_nonneg (show 0≤g by grind) s;unfold site;grind
private theorem inc_nn {J:RatLift R}(Q:Roots J)(u:W→R)(h:∀w,0≤u w)(w:W):0≤incoming Q u w:=by
  cases w with
  | nil=>exact Std.le_refl _
  | cons b w=>exact OrderedRing.mul_nonneg (Std.le_of_lt (edge_pos Q (terminal w) b)) (h w)
theorem local_lower {J:RatLift R}(Q:Roots J)(g:R)(f u:W→R)(f0:∀w,0≤f w)(u0:∀w,0≤u w)
    (row:solves Q g f u)(w:W):
    f w≤site Q g w*u w ∧ incoming Q u w≤site Q g w*u w ∧
      ∀b,coef Q w b*u (b::w)≤site Q g w*u w:=by
  have h(k:Bool):0≤coef Q w k*u (k::w):=OrderedRing.mul_nonneg
    (Std.le_of_lt (edge_pos Q (terminal w) k)) (u0 _)
  have a:=h true;have b:=h false;have tail:=inc_nn Q u u0 w;have eq:=row w;have s:=f0 w
  refine ⟨by grind,by grind,?_⟩;intro k;cases k <;>grind
theorem improving {J:RatLift R}(Q:Roots J)(g:R)(f u:W→R)(f0:∀w,0≤f w)(u0:∀w,0≤u w)
    (row:solves Q g f u)(source:∃w,0<f w)(w:W):0<u w:=by
  have up(b:Bool)(w:W)(z:u (b::w)=0):u w=0:=by
    have l:coef Q w b*u w≤site Q g (b::w)*u (b::w):=(local_lower Q g f u f0 u0 row (b::w)).2.1
    rw [z,Semiring.mul_zero] at l
    apply Classical.byContradiction;intro nz
    have p:=OrderedRing.mul_pos (edge_pos Q (terminal w) b) (show 0<u w by have h:=u0 w;grind)
    change 0<coef Q w b*u w at p;grind
  have dn(b:Bool)(w:W)(z:u w=0):u (b::w)=0:=by
    have l:=(local_lower Q g f u f0 u0 row w).2.2 b
    rw [z,Semiring.mul_zero] at l
    apply Classical.byContradiction;intro nz
    have p:=OrderedRing.mul_pos (edge_pos Q (terminal w) b) (show 0<u (b::w) by have h:=u0 (b::w);grind)
    change 0<coef Q w b*u (b::w) at p;grind
  have toRoot(v:W)(z:u v=0):u []=0:=by
    induction v with | nil=>exact z | cons b v ih=>exact ih (up b v z)
  have fromRoot(v:W)(z:u []=0):u v=0:=by
    induction v with | nil=>exact z | cons b v ih=>exact dn b v ih
  apply Classical.byContradiction;intro no
  have uz:u w=0:=by have h:=u0 w;grind
  obtain ⟨v,hit⟩:=source
  have vz:=fromRoot v (toRoot w uz)
  have l:=(local_lower Q g f u f0 u0 row v).1
  rw [vz,Semiring.mul_zero] at l;grind

/-- One explicit shortest-path lower coefficient per actual graph word.
For the bare unit source this bound persists as the exterior wall goes
to infinity. It does not assert that nonlocal propagation has this
small magnitude, only that destructive sign cancellation cannot erase it. -/
def gain {J:RatLift R}(Q:Roots J)(g:R):W→R
  | []=>(site Q g [])⁻¹
  | b::w=>(site Q g (b::w))⁻¹*coef Q w b*gain Q g w
private theorem invpos(x:R)(h:0<x):0<x⁻¹:=by
  have c:=Field.mul_inv_cancel (Preorder.ne_of_gt h)
  apply Classical.byContradiction;intro no
  have n:=OrderedRing.mul_nonneg (Std.le_of_lt h) (show 0≤ -x⁻¹ by grind);grind
theorem gain_pos {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(w:W):0<gain Q g w:=by
  induction w with
  | nil=>exact invpos _ (site_pos Q g ok _)
  | cons b w ih=>exact OrderedRing.mul_pos (OrderedRing.mul_pos
      (invpos _ (site_pos Q g ok _)) (edge_pos Q (terminal w) b)) ih
theorem path_lower {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(f u:W→R)(f0:∀w,0≤f w)(u0:∀w,0≤u w)
    (row:solves Q g f u)(w:W):gain Q g w*f []≤u w:=by
  have divide(x y a:R)(p:0<a)(h:x≤a*y):a⁻¹*x≤y:=by
    have m:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt (invpos _ p))
    have c:=Field.inv_mul_cancel (Preorder.ne_of_gt p)
    have k:=congrArg (fun v:R=>v*y) c;grind
  induction w with
  | nil=>exact divide _ _ _ (site_pos Q g ok _) (local_lower Q g f u f0 u0 row []).1
  | cons b w ih=>
    have l:coef Q w b*u w≤site Q g (b::w)*u (b::w):=(local_lower Q g f u f0 u0 row (b::w)).2.1
    have le:=OrderedRing.mul_le_mul_of_nonneg_left ih (Std.le_of_lt (edge_pos Q (terminal w) b))
    change coef Q w b*(gain Q g w*f [])≤coef Q w b*u w at le
    have div:=divide _ _ _ (site_pos Q g ok _) (Std.le_trans le l)
    dsimp only [gain];grind
#print axioms improving
#print axioms path_lower
end LQG.Canonical.BareEdge
