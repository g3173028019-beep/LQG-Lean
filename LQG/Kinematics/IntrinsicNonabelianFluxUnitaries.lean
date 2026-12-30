import LQG.Kinematics.IntrinsicAnalyticSurfaceFlux
/-! The nonabelian product law and inverse hold on the actual AL Hilbert
space, without taking an intersection of uncountably many full-measure
sets. Pointwise covariance rotates the inserted flux at its own point. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def sample (s:Seeds) : AnalyticLines.Connection := read (generate s)
theorem sampled:MeasurePreserving sample seedLaw law:=read_law.comp generate_law
def samplePull:Hilbert→ₗᵢ[ℂ]Lp ℂ 2 seedLaw:=Lp.compMeasurePreservingₗᵢ ℂ _ sampled
theorem commute_read (S:Curved.Level) (h:Point→SU2) (z:Copies):pulse S h (read z)=read (fullPulse S h z):=congrFun (comparison S h) z
theorem sample_one (S:Curved.Level) (v:Seeds):pulse S (fun _=>1) (sample v)=sample v:=by
  unfold sample;rw [commute_read];apply congrArg read;funext c
  exact Curved.Flux.one_field (level S c) (v c)
theorem sample_mul (S:Curved.Level) (h k:Point→SU2) (v:Seeds):
    pulse S h (pulse S k (sample v))=pulse S (fun p=>h p*k p) (sample v):=by
  unfold sample;rw [commute_read,commute_read,commute_read]
  apply congrArg read;funext c;exact Curved.Flux.mul_field (level S c) (profile h c) (profile k c) (v c)
private theorem same {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B} {f g:A→B}
    (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (u:Lp ℂ 2 ν) (e:f=g):
    Lp.compMeasurePreserving f hf u=Lp.compMeasurePreserving g hg u:=by subst g;rfl
theorem id_U (S:Curved.Level) (u:Hilbert):fluxU S (fun _=>1) u=u:=by
  apply samplePull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ u
  rw [←Lp.compMeasurePreserving_comp_apply];apply same;exact funext (sample_one S)
theorem mul_U (S:Curved.Level) (h k:Point→SU2) (u:Hilbert):fluxU S h (fluxU S k u)=fluxU S (fun p=>k p*h p) u:=by
  apply samplePull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply same;exact funext (sample_mul S k h)
def unitaryFlux (S:Curved.Level) (h:Point→SU2):Hilbert≃ₗᵢ[ℂ]Hilbert:=LinearIsometryEquiv.ofSurjective (fluxU S h)
  (fun u=>⟨fluxU S (fun p=>(h p)⁻¹) u,by rw [mul_U];simpa only [inv_mul_cancel] using id_U S u⟩)
abbrev adj:=Curved.GeneralSurface.adj
theorem gauge_intertwines (S:Curved.Level) (g h:Point→SU2) (A:Connection):pulse S (adj g h) (gauge g A)=gauge g (pulse S h A):=by
  funext e
  let L:=level S e.c;let a:=simulated e.c A;let q:Curved.Request:=(template,(chart e.c).clock e.start,(chart e.c).clock e.finish)
  let G:=profile g e.c;let H':=profile h e.c
  change Curved.Flux.all L (adj G H') (simulated e.c (gauge g A)) (.inr q)=g e.start*Curved.Flux.all L H' a (.inr q)*(g e.finish)⁻¹
  have localEq:Curved.Flux.Agree q (simulated e.c (gauge g A)) (Curved.graph.gauge G a):=by intro s _ t _;rfl
  rw [Curved.Flux.all_agree L (adj G H') q localEq,Curved.GeneralSurface.curved_gauge]
  change g ((chart e.c).path ((chart e.c).clock e.start))*_*(g ((chart e.c).path ((chart e.c).clock e.finish)))⁻¹=_
  rw [eval _ e.beg,eval _ e.stop]
theorem gauge_U (S:Curved.Level) (g h:Point→SU2) (u:Hilbert):G g (fluxU S (adj g h) u)=fluxU S h (G g u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply];apply same;exact funext (gauge_intertwines S g h)
#print axioms unitaryFlux
#print axioms gauge_U
end LQG.Kinematics.Graph.AnalyticLines.Slices
