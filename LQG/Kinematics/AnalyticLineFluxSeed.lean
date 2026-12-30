import LQG.Kinematics.AnalyticLineCharts
/-! A common one-dimensional clock on each spatial supporting affine line
makes a simultaneous layer of actual curved-surface contacts a
Haar-preserving triangular action on the complete old PL frame bank.
Comparison with the already checked curved contact algorithm is on
frame values at actual spatial positions, not an analogy. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open MeasureTheory PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def oldActive (S:Level) (p:ℝ) (i:Flag):Prop:=
  if g:Genuine i.1 then let D:=chart i.1 g
                        Flux.active (virtualLevel D S) p (template,D.time i.2) else False
def oldAnchor (p:ℝ) (i:Flag):Flag:=
  if g:Genuine i.1 then (i.1,(chart i.1 g).embed p) else i
def oldVal (p:ℝ) (h:Point→SU2) (i:Flag):SU2:=
  if g:Genuine i.1 then h ((chart i.1 g).embed p) else 1
theorem pinned (S:Level) (p:ℝ) (i:Flag):oldActive S p i→¬oldActive S p (oldAnchor p i):=by
  intro live
  by_cases g:Genuine i.1
  · have E:oldAnchor p i=(i.1,(chart i.1 g).embed p):=by simp [oldAnchor,g]
    rw [E];simp only [oldActive,dif_pos g]
    rw [(chart i.1 g).time_embed];exact Flux.pin_false _ _ _
  · simp [oldActive,g] at live
def oldStep (S:Level) (p:ℝ) (h:Point→SU2):=Surface.twist (oldActive S p) (oldAnchor p) (oldVal p h)
theorem oldStep_law (S:Level) (p:ℝ) (h:Point→SU2):
    MeasurePreserving (oldStep S p h) (edgeLaw Flag) (edgeLaw Flag):=Surface.twist_haar _ _ _ (pinned S p)
def oldRun (S:Level) (h:Point→SU2):List ℝ→PL.Frames→PL.Frames
  | [],w=>w
  | p::ps,w=>oldStep S p h (oldRun S h ps w)
theorem oldRun_law (S:Level) (h:Point→SU2) (ps:List ℝ):
    MeasurePreserving (oldRun S h ps) (edgeLaw Flag) (edgeLaw Flag):=by
  induction ps with | nil=>exact MeasurePreserving.id _ | cons p ps ih=>exact (oldStep_law S p h).comp ih
theorem mirror {L:Line} (g:Genuine L) (S:Level) (h:Point→SU2) (ps:List ℝ) (w:PL.Frames) (t:ℝ):
    let D:=chart L g
    (Flux.run (virtualLevel D S) (profile D h) ps (vSeed D w)).2 (template,t)=oldRun S h ps w (L,D.embed t):=by
  dsimp only;let D:=chart L g
  induction ps generalizing t with
  | nil=>rfl
  | cons p ps ih=>
    let V:=Flux.run (virtualLevel D S) (profile D h) ps (vSeed D w)
    let W:=oldRun S h ps w
    change Flux.frames (virtualLevel D S) p (profile D h) V.2 (template,t)=oldStep S p h W (L,D.embed t)
    have eq:oldActive S p (L,D.embed t) ↔ Flux.active (virtualLevel D S) p (template,t):=by
      simp only [oldActive,dif_pos g];rw [D.time_embed]
    have anchor:oldAnchor p (L,D.embed t)=(L,D.embed p):=by simp [oldAnchor,g,D]
    have value:oldVal p h (L,D.embed t)=h (D.embed p):=by simp [oldVal,g,D]
    by_cases pos:Flux.active (virtualLevel D S) p (template,t)
    · have yes:=eq.mpr pos
      simp only [Flux.frames,oldStep,Surface.twist,pos,yes,ite_true,Flux.anchor,Flux.value,anchor,value]
      change (V.2 (template,p)*h (D.embed p)*(V.2 (template,p))⁻¹)*V.2 (template,t)=_
      exact congrArg₂ (fun x y:SU2=>(x*h (D.embed p)*x⁻¹)*y) (ih p) (ih t)
    · have no:=mt eq.mp pos
      simp only [Flux.frames,oldStep,Surface.twist,pos,no,ite_false];exact ih t
#print axioms oldRun_law
#print axioms mirror
end LQG.Kinematics.Graph.Curved.GeneralSurface
