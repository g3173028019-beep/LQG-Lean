import LQG.Kinematics.NonabelianFluxParametrizationInvariant
import LQG.Kinematics.TransportedIntrinsicClocks
/-! Full spatial covariance of the genuine analytic-surface flux under
every ambient globally real-analytic diffeomorphism in three dimensions.
The operator compares the actual transported hypersurface and the transported
local SU(2) field, including reversed carrier clocks and tangent germs. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
def localSeed (c:Carrier) (w:Bank):Curved.Seed:=(fun _=>1,fun i=>w ⟨c,(chart c).path i.2,path_in _ _⟩)
theorem simulated_observe (c:Carrier) (w:Bank):simulated c (observe w)=Curved.connection (localSeed c w):=by
  funext e;rcases e with e|⟨b,s,t⟩
  · change (1:SU2)=(1:SU2)⁻¹*1;simp
  · rfl
theorem arc_hol (c:Carrier) (w:Bank) (s t:ℝ):Curved.connection (localSeed c w) (Curved.arc template s t)=observe w (atPoint c s t):=rfl
theorem moved_time (F:Diff) (c:Carrier) {x:Point} (hx:x∈c.val):
    changeClock F c ((chart c).clock x)=(chart (image F c)).clock (F.val x):=by
  change (chart (image F c)).clock (F.val ((chart c).path ((chart c).clock x)))=_
  rw [eval _ hx]
theorem flux_covariant_field (F:Diff) (S:Curved.Level) (h:Point→SU2) (w:Bank):
    pulse S h (pull F (observe w))=pull F (pulse (pushLevel F S) (pushProfile F h) (observe w)):=by
  funext e
  let c:=e.c;let d:=image F c;let r:=changeClock F c
  have hol:∀s t,Curved.connection (localSeed c (frames F w)) (Curved.arc template s t)=Curved.connection (localSeed d w) (Curved.arc template (r s) (r t)):=by
    intro s t;rw [arc_hol,arc_hol]
    change observe w ((atPoint c s t).move F)=_
    rw [at_move]
  have res:=Curved.Flux.Reparam.transport r (clocks_height F S c) (clocks_profile F h c) _ _ hol ((chart c).clock e.start) ((chart c).clock e.finish)
  change Curved.Flux.all (level S c) (profile h c) (simulated c (observe (frames F w))) (Curved.arc template ((chart c).clock e.start) ((chart c).clock e.finish))=Curved.Flux.all (level (pushLevel F S) d) (profile (pushProfile F h) d) (simulated d (observe w)) (Curved.arc template ((chart d).clock (F.val e.start)) ((chart d).clock (F.val e.finish)))
  rw [simulated_observe,simulated_observe,←moved_time F c e.beg,←moved_time F c e.stop]
  exact res
def observPull:Hilbert→ₗᵢ[ℂ]Lp ℂ 2 framesLaw:=Lp.compMeasurePreservingₗᵢ ℂ _ observed
theorem flux_covariant_U (F:Diff) (S:Curved.Level) (h:Point→SU2) (u:Hilbert):
    U F (fluxU S h u)=fluxU (pushLevel F S) (pushProfile F h) (U F u):=by
  apply observPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))
  simp only [←Lp.compMeasurePreserving_comp_apply];apply samePull;exact funext (flux_covariant_field F S h)
where
  samePull {A B:Type} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B} {f g:A→B}
      (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g):
      Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v:=by subst g;rfl
#print axioms flux_covariant_field
#print axioms flux_covariant_U
end LQG.Kinematics.Graph.AnalyticLines.Slices
