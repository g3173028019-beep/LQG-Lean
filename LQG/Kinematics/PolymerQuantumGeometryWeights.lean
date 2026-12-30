import LQG.Kinematics.PolymerCubicGradientNoShift
import LQG.Kinematics.PolymerRegularCoherenceVariance
/-! Quantum-gravitational edge dressings need not commute or even stay
on a single spin network. At a fixed charge ket the independent matter
dipoles still prevent *any geometry-only* counterterm from canceling
their images. Derive a lower bound from just the mean cell weights. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed
open Lean.Grind Matter.Detours.Rig Window.Weyl
variable {X K C G:Type} [DecidableEq X] [CommRing K] [CommRing C]
/-- Fiber vectors in a common gravitational Hilbert space G, with a
complex Hermitian metric. Only the sign rule is needed for exact Gram
data. The lower bounds later use norm positivity/Cauchy--Schwarz. -/
structure Fiber (G C:Type) where
 negative:G→G
 pair:G→G→C
 neg_pair:∀u v,pair (negative u) (negative v)=pair u v
variable (M:List X)(m:Motion X→Prop)
def amplitude {O:Type}[DecidableEq O](F:Fiber G C)(u v:List (O×G)):C:=
 fold u (fun x=>fold v (fun y=>if x.1=y.1 then F.pair x.2 y.2 else 0))
def packet (F:Fiber G C)(s:K)(o:Basis M m K)(l:List (Arrow M))(d:G)(w:Arrow M→G):
 List (Basis M m K × G):=(vertices l).map (fun i=>(carrier M m s o i,
  match i with | none=>d | some a=>F.negative (w a)))
theorem fiber_gram (F:Fiber G C)(s:K)(nz:s≠0)(two:s≠ -s)(o:Basis M m K)
 [DecidableEq (Basis M m K)](l:List (Arrow M))(u:l.Nodup)(d e:G)(w v:Arrow M→G):
 amplitude F (packet M m F s o l d w) (packet M m F s o l e v)=
 F.pair d e+fold l (fun a=>F.pair (w a) (v a)):=by
 classical
 let pv (b:G)(f:Arrow M→G):Option (Arrow M)→G
   | none=>b | some a=>F.negative (f a)
 unfold amplitude packet;rw [mapped]
 have h (i:Option (Arrow M))(hi:i∈vertices l):fold ((vertices l).map (fun j=>(carrier M m s o j,pv e v j)))
   (fun y=>if carrier M m s o i=y.1 then F.pair (pv d w i) y.2 else 0)=F.pair (pv d w i) (pv e v i):=by
   rw [mapped,congr_fold (vertices l) _ (fun j=>if i=j then F.pair (pv d w i) (pv e v j) else 0)
     (by intro j _;simp only [index_exact M m s nz two o])]
   rw [one_site (vertices l) (no_dup l u) i (fun j=>F.pair (pv d w i) (pv e v j))];simp [hi]
 rw [congr_fold (vertices l) _ _ h]
 dsimp [vertices,pv,fold];rw [mapped];congr 1;apply congr_fold;intro a _;exact F.neg_pair _ _
theorem fence (F:Fiber G C)(s:K)(nz:s≠0)(two:s≠ -s)(o:Basis M m K)
 [DecidableEq (Basis M m K)](l:List (Arrow M))(w:Arrow M→G)(sym:∀a∈l,w (rev M a)=w a)
 (u:(l++l.map (rev M)).Nodup)(d:G):
 let p:=packet M m F s o (l++l.map (rev M)) d w
 amplitude F p p=F.pair d d+2*fold l (fun a=>F.pair (w a) (w a)):=by
 change amplitude _ _ _=_
 rw [fiber_gram M m F s nz two o _ u,fold_join,mapped]
 have eq:fold l (fun a=>F.pair (w (rev M a)) (w (rev M a)))=fold l (fun a=>F.pair (w a) (w a)):=by
   apply congr_fold;intro a ha;rw [sym a ha]
 rw [eq];grind
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem square (x:R):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have n:0≤ -x:=by grind
   have z:=OrderedRing.mul_nonneg n n;grind
theorem pos_fold {T:Type}(l:List T)(f:T→R)(pos:∀x∈l,0≤f x):0≤fold l f:=by
 have h:=Detector.term_le l (fun _=>0) f pos;rw [fold_nil] at h;exact h
theorem val_nonnegative (k:Nat):0≤(Window.val k:R):=by
 induction k with | zero=>dsimp [Window.val,Matter.Binary.countK];grind
                  | succ k ih=>change 0≤(Window.val k:R)+1;grind
/-- Apply to real expected weights z_e=Re<g,W_e g>, ‖g‖=1, and
ν_e=‖W_e g‖². Their termwise z_e²≤ν_e is ordinary Cauchy--Schwarz.
Weights need not commute, be identical, or have small variance. -/
theorem jensen (l:List R)(ν:R)(total:fold l (fun z=>z*z)≤ν):
 (fold l (fun z=>z))*(fold l (fun z=>z))≤Window.val l.length*ν:=by
 have pos:0≤Detector.pairs l (fun x y=>(x-y)*(x-y)):=by
   apply pos_fold;intro a _;apply pos_fold;intro b _;exact square _
 rw [Detector.total_variance] at pos
 have n:=val_nonnegative (R:=R) l.length
 have d:=OrderedRing.mul_nonneg n (show 0≤ν-fold l (fun z=>z*z) by grind)
 dsimp [Detector.first,Detector.second] at pos;grind
#print axioms fiber_gram
#print axioms fence
#print axioms jensen
end LQG.Kinematics.Polymer.Bond.Dressed
