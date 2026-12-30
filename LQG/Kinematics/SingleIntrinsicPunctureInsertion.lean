import LQG.Kinematics.IntrinsicPrivateTransverseCut
import LQG.Kinematics.SmoothFluxSampling
/-! An actual spatial level through a private puncture has exactly one
contact on its target line. Crossing cells acquire a genuine SU(2)
insertion between the two subholonomies; same-side cells are unaffected.
The two subholonomies are not replaced by a coarse endpoint rotation. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.PrivateCut
open PL Set Filter
open scoped Topology
open Slices (pulse profile level template)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev V (c:Carrier) (x:ℝ):=level (slice c x) c
theorem not_contained (c:Carrier) (x:ℝ):¬Curved.contained (V c x) template:=by
  intro e;have a:=congrFun e (x+1);rw [slice_height] at a;change x+1-x=0 at a;linarith
theorem only_contact (c:Carrier) (x s t:ℝ):Curved.contacts (V c x) (template,s,t)⊆{x}:=by
  intro p hp;have e:=((Curved.is_contact (not_contained c x)).mp hp).2
  rw [slice_height,sub_eq_zero] at e;simpa only [Finset.mem_singleton] using e
theorem goes_right (c:Carrier) (x t:ℝ):Curved.Flux.active (V c x) x (template,t) ↔ x<t:=by
  have pos:Curved.plusRight (V c x) template x:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi x)] with y hy
    rw [slice_height];exact sub_pos.mpr hy
  have neg:¬Curved.plusLeft (V c x) template x:=by
    intro h;obtain ⟨y,hy,bad⟩:=(Filter.Eventually.and (self_mem_nhdsWithin (s:=Iio x)) h).exists
    rw [slice_height] at bad;exact (not_lt_of_ge (le_of_lt (show y<x from hy))) (sub_pos.mp bad)
  simp [Curved.Flux.active,not_contained,slice_height,pos,neg]
theorem one_cut (c:Carrier) (x s t:ℝ) (h:PL.Point→SU2) (A:Connection):
    pulse (slice c x) h A (atPoint c s t)=Curved.Flux.pulse (V c x) x (profile h c) (Slices.simulated c A) (Curved.arc template s t):=by
  change Curved.Flux.all (V c x) (profile h c) (Slices.simulated c A) (Curved.arc template ((chart c).clock ((chart c).path s)) ((chart c).clock ((chart c).path t)))=_
  rw [Chart.read,Chart.read]
  have eq:=Curved.Flux.finite_reduction (S:=V c x) (template,s,t) {x} (only_contact c x s t) (profile h c) (Slices.simulated c A)
  simpa only [Curved.Flux.all,Curved.arc,Finset.sort_singleton,Curved.Flux.batch] using eq.symm
theorem crosses (c:Carrier) {x s t:ℝ} (sx:s<x) (xt:x<t) (g:SU2) (A:Connection):
    pulse (slice c x) (Surface.spike ((chart c).path x) g) A (atPoint c s t)=A (atPoint c s x)*g*A (atPoint c x t):=by
  rw [one_cut,Curved.Flux.enters (mt (goes_right c x s).mp sx.asymm) ((goes_right c x t).mpr xt)]
  change A _*Surface.spike ((chart c).path x) g ((chart c).path x)*A _=_
  simp [Surface.spike]
theorem misses (c:Carrier) (x s t:ℝ) (same:x<s ↔ x<t) (h:PL.Point→SU2) (A:Connection):
    pulse (slice c x) h A (atPoint c s t)=A (atPoint c s t):=by
  rw [one_cut,Curved.Flux.same (((goes_right c x s).trans same).trans (goes_right c x t).symm)]
  rfl
theorem other_line (c d:Carrier) (x:ℝ) (off:(chart c).path x∉d.val) (g:SU2) (w:Bank) (s t:ℝ):
    pulse (slice c x) (Surface.spike ((chart c).path x) g) (observe w) (atPoint d s t)=observe w (atPoint d s t):=by
  have hp:profile (Surface.spike ((chart c).path x) g) d=fun _=>1:=by
    funext p;apply if_neg;intro eq;exact off (eq ▸ path_in d (p 0))
  change Curved.Flux.all _ (profile _ d) (Slices.simulated d (observe w)) (Curved.arc template ((chart d).clock ((chart d).path s)) ((chart d).clock ((chart d).path t)))=_
  rw [Chart.read,Chart.read,hp,Slices.simulated_observe,Curved.Flux.one_field];rfl
#print axioms crosses
#print axioms misses
#print axioms other_line
end LQG.Kinematics.Graph.AnalyticLines.PrivateCut
