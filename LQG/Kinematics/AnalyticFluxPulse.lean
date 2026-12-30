import LQG.Kinematics.AnalyticSurfaceGerms
/-! A simultaneous flux insertion at one parameter value on every curved
carrier meeting the actual analytic level there. The two incident germs
are determined separately by their geometric signs. The contact frame
itself does not move under the positive-germ endpoint convention. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def active (S:Level) (p:ℝ) (i:Flags):Prop:=¬contained S i.1 ∧ height S i.1 p=0 ∧
  (i.2 < p ∧ plusLeft S i.1 p ∨ p < i.2 ∧ plusRight S i.1 p)
def anchor (p:ℝ) (i:Flags):Flags:=(i.1,p)
def value (p:ℝ) (h:Point→SU2) (i:Flags):SU2:=h (aSite i.1 p)
theorem pinned (S:Level) (p:ℝ) (i:Flags):¬active S p (anchor p i):=by simp [active,anchor]
def frames (S:Level) (p:ℝ) (h:Point→SU2):=Surface.twist (active S p) (anchor p) (value p h)
theorem frames_haar (S:Level) (p:ℝ) (h:Point→SU2):
    MeasurePreserving (frames S p h) (edgeLaw Flags) (edgeLaw Flags):=
  Surface.twist_haar _ _ _ (fun i _=>pinned S p i)
def insertAt (a:Edge→SU2) (c:AnalyticCurve) (s p t:ℝ) (h:SU2):SU2:=a (arc c s p)*h*a (arc c p t)
def pulse (S:Level) (p:ℝ) (h:Point→SU2) (a:Edge→SU2):Edge→SU2
  | .inl e=>a (.inl e)
  | .inr (c,s,t)=>
    if active S p (c,s) then
      if active S p (c,t) then a (arc c s t) else insertAt a c s p t (h (aSite c p))⁻¹
    else if active S p (c,t) then insertAt a c s p t (h (aSite c p)) else a (arc c s t)
theorem same {S:Level} {p s t:ℝ} {c:AnalyticCurve} (eq:active S p (c,s) ↔ active S p (c,t))
    (h:Point→SU2) (a:Edge→SU2):pulse S p h a (arc c s t)=a (arc c s t):=by
  by_cases l:active S p (c,s) <;> simp [arc,pulse,l,←eq]
theorem enters {S:Level} {p s t:ℝ} {c:AnalyticCurve} (l:¬active S p (c,s)) (r:active S p (c,t))
    (h:Point→SU2) (a:Edge→SU2):pulse S p h a (arc c s t)=insertAt a c s p t (h (aSite c p)):=by simp [arc,pulse,l,r]
theorem exits {S:Level} {p s t:ℝ} {c:AnalyticCurve} (l:active S p (c,s)) (r:¬active S p (c,t))
    (h:Point→SU2) (a:Edge→SU2):pulse S p h a (arc c s t)=insertAt a c s p t (h (aSite c p))⁻¹:=by simp [arc,pulse,l,r]
theorem pulse_meas (S:Level) (p:ℝ) (h:Point→SU2):Measurable (pulse S p h):=by
  apply measurable_pi_iff.mpr;rintro (e|⟨c,s,t⟩)
  · exact measurable_pi_apply _
  · by_cases l:active S p (c,s) <;> by_cases r:active S p (c,t) <;> simp only [pulse,l,r,if_true,if_false,insertAt] <;> fun_prop
def onSeed (S:Level) (p:ℝ) (h:Point→SU2) (v:Seed):Seed:=(v.1,frames S p h v.2)
theorem onSeed_law (S:Level) (p:ℝ) (h:Point→SU2):MeasurePreserving (onSeed S p h) seedLaw seedLaw:=
  (MeasurePreserving.id (edgeLaw Flag)).prod (frames_haar S p h)
theorem on_field (S:Level) (p:ℝ) (h:Point→SU2) (v:Seed):
    pulse S p h (connection v)=connection (onSeed S p h v):=by
  funext e;rcases e with e|⟨c,s,t⟩
  · rfl
  · by_cases l:active S p (c,s) <;> by_cases r:active S p (c,t) <;>
      simp [pulse,l,r,connection,onSeed,frames,Surface.twist,anchor,value,insertAt,arc,mul_assoc]
theorem pulse_law (S:Level) (p:ℝ) (h:Point→SU2):MeasurePreserving (pulse S p h) Curved.law Curved.law:=by
  refine ⟨pulse_meas S p h,?_⟩
  rw [Curved.law,Measure.map_map (pulse_meas ..) measurable_connection,
    show pulse S p h ∘ connection=connection ∘ onSeed S p h from funext (on_field S p h),
    ←Measure.map_map measurable_connection (onSeed_law S p h).measurable,(onSeed_law S p h).map_eq]
def batch (S:Level) (h:Point→SU2):List ℝ→(Edge→SU2)→Edge→SU2
  | [],a=>a
  | p::ps,a=>pulse S p h (batch S h ps a)
theorem batch_law (S:Level) (h:Point→SU2) (P:List ℝ):MeasurePreserving (batch S h P) law law:=by
  induction P with
  | nil=>exact MeasurePreserving.id _
  | cons p ps ih=>exact (pulse_law S p h).comp ih
#print axioms on_field
#print axioms pulse_law
#print axioms batch_law
end LQG.Kinematics.Graph.Curved.Flux
