import LQG.Kinematics.PolymerFiniteWeylQuadrature
import LQG.Kinematics.PolymerVertexCoherenceDetector
/-! Compare the *same finite positive coherence effect* with any regular
scalar law having a second moment M. The double-frequency error is
bounded by M times the exact frequency variance, not just a coarse
small-frequency estimate for independent measurements. -/
namespace LQG.Kinematics.Polymer.Detector
open Lean.Grind Matter.Detours.Rig Window
variable {R:Type} [CommRing R]
def first (l:List R):R:=fold l (fun x=>x)
def second (l:List R):R:=fold l (fun x=>x*x)
def pairs (l:List R)(f:R→R→R):R:=fold l (fun x=>fold l (f x))
theorem fold_sub {T:Type}(l:List T)(f g:T→R):
 fold l (fun x=>f x-g x)=fold l f-fold l g:=Window.Weyl.fold_sub l f g
theorem row_variance (l:List R)(x:R):fold l (fun y=>(x-y)*(x-y))=
 val l.length*(x*x)-(2*first l)*x+second l:=by
 have e:fold l (fun y=>(x-y)*(x-y))=fold l (fun y=>(x*x-(2*x)*y)+y*y):=by
   apply congr_fold;intro y _;grind
 rw [e,fold_add,fold_sub,fold_const,fold_mul];dsimp [first,second];grind
theorem total_variance (l:List R):pairs l (fun x y=>(x-y)*(x-y))=
 2*(val l.length*second l-first l*first l):=by
 unfold pairs;simp only [row_variance];rw [fold_add,fold_sub,fold_mul,fold_mul,fold_const]
 dsimp [first,second];grind
theorem scale_pairs (l:List R)(r:R)(f:R→R→R):pairs l (fun x y=>r*f x y)=r*pairs l f:=by
 unfold pairs;simp only [fold_mul]
theorem one_minus (l:List R)(f:R→R→R):pairs l (fun x y=>1-f x y)=val l.length*val l.length-pairs l f:=by
 unfold pairs;simp only [fold_sub,fold_const];grind
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem term_le {T:Type}(l:List T)(f g:T→R)(h:∀i∈l,f i≤g i):fold l f≤fold l g:=by
 induction l with
 | nil=>dsimp [fold];grind
 | cons a l ih=>dsimp [fold];have q:=h a (by simp);have t:=ih (fun x hx=>h x (by simp [hx]));grind
/-- coh(a,b) is the real regular characteristic function at b−a. A
regular law of second moment M satisfies the displayed local inequality
by 1−cos(t)≤t²/2 and integration. This estimate does not assume a
Gaussian or a vanishing scalar mean. -/
theorem regular_bound (l:List R)(M:R)(coh:R→R→R)
 (local_bound:∀x∈l,∀y∈l,2*(1-coh x y)≤M*((x-y)*(x-y))):
 val l.length*val l.length-pairs l coh ≤ M*(val l.length*second l-first l*first l):=by
 have h:pairs l (fun x y=>2*(1-coh x y))≤pairs l (fun x y=>M*((x-y)*(x-y))):=by
   apply term_le;intro x hx;apply term_le;intro y hy;exact local_bound x hx y hy
 rw [scale_pairs,one_minus,scale_pairs,total_variance] at h;grind
#print axioms total_variance
#print axioms regular_bound
end LQG.Kinematics.Polymer.Detector
