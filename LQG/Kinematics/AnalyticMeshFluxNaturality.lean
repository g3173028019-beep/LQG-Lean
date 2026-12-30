import LQG.Kinematics.AnalyticMeshProjectionComposition
/-! The exponentiated geometric surface flux *commutes with physical
coarse graining*. This uses one-sided signs on the actual interiors,
including entire contained curves. Pairwise cancellation is proved for
any additional marked vertices and any fine generalized connection. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
theorem side_of_zero {f:R→V R}{m:List (V R)}(a:Atom f m)(H:V R→R)(Z:∀t,openRange a.lo a.hi t→H (f t)=0):
 side a H=.on:=by
 obtain ⟨t,ht⟩:=midpoint_inside a.lo a.hi a.direction
 have e:=Z t ht
 have p:¬∀t,openRange a.lo a.hi t→0<H (f t):=by intro Q;have h:=Q t ht;grind
 have n:¬∀t,openRange a.lo a.hi t→H (f t)<0:=by intro Q;have h:=Q t ht;grind
 simp only [side,if_neg p,if_neg n]
theorem side_of_below {f:R→V R}{m:List (V R)}(a:Atom f m)(H:V R→R)(N:∀t,openRange a.lo a.hi t→H (f t)<0):
 side a H=.below:=by
 obtain ⟨t,ht⟩:=midpoint_inside a.lo a.hi a.direction
 have n:=N t ht;have p:¬∀t,openRange a.lo a.hi t→0<H (f t):=by intro Q;have h:=Q t ht;grind
 simp only [side,if_neg p,if_pos N]
theorem subside {f:R→V R}{m M:List (V R)}(a:Atom f m)(b:Atom f M)(l:a.lo≤b.lo)(u:b.hi≤a.hi)
 (H:V R→R)(ok:surfaceAdapted f H a):side b H=side a H:=by
 have openB:∀t,openRange b.lo b.hi t→openRange a.lo a.hi t:=by intro t h;obtain ⟨p,q⟩:=h;constructor <;> grind
 rcases ok with all|pos|neg
 · rw [side_of_zero b H (fun t h=>all t (closed_of_open (openB t h))),side_of_zero a H (fun t h=>all t (closed_of_open h))]
 · have p:∀t,openRange b.lo b.hi t→0<H (f t):=fun t h=>pos t (openB t h)
   simp only [side,if_pos p,if_pos pos]
 · rw [side_of_below b H (fun t h=>neg t (openB t h)),side_of_below a H neg]
theorem acted_tree {f:R→V R}{m M:List (V R)}(a:Atom f m)(H:V R→R)(K:V R→Spin R)(ok:surfaceAdapted f H a)
 (W:GeometricRead M)(T:Tree f M a.lo a.hi):
 readTree ((W.acted H K).value f) T=weyl H K a (readTree (W.value f) T):=by
 let fixed:=atVertex H K (side a H)
 have outer:readTree ((W.acted H K).value f) T=readTree (framed (W.value f) fixed) T:=by
   apply read_congr;intro e inside;obtain ⟨lo,hi⟩:=bounds_tree T e inside
   change weyl H K e (W.value f e)=framed (W.value f) fixed e
   simp only [weyl,framed,fixed,subside a e lo hi H ok]
 exact outer.trans (gauge_tree (W.value f) fixed T)
theorem projective_weyl (complete:orderComplete R){m M:List (V R)}(inc:∀x∈m,x∈M)(W:GeometricRead M)(p:Carrier m)
 (H:V R→R)(K:V R→Spin R)(ok:surfaceAdapted p.f H p.atom):
 directedValue (projectFine inc (W.acted H K)) p.atom=weyl H K p.atom (directedValue (projectFine inc W) p.atom):=by
 let T:=canonTree inc p
 rw [coarse_value complete inc (W.acted H K) p T,coarse_value complete inc W p T]
 exact acted_tree p.atom H K ok W T
#print axioms projective_weyl
end LQG.Kinematics.AnalyticMesh
