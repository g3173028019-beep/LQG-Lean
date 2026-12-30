import LQG.Kinematics.GeneralAnalyticSurface
/-! The chosen line chart never makes the transformations of overlapping
segments independent. Restriction to a line gives precisely one functor
with the true spatial height pulled back to that line. This forces the
nonabelian composition law for arbitrary analytic surfaces on old paths. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
theorem batch_diagonal (S:Level) (h:Point→SU2) (ps:List ℝ) (a:Edge→SU2) (c:AnalyticCurve) (t:ℝ):
    Flux.batch S h ps a (arc c t t)=a (arc c t t):=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>exact (Flux.same (S:=S) (p:=p) Iff.rfl _ _).trans ih
theorem all_diagonal (S:Level) (h:Point→SU2) (a:Edge→SU2) (c:AnalyticCurve) (t:ℝ):
    Flux.all S h a (arc c t t)=a (arc c t t):=batch_diagonal S h ((contacts S (c,t,t)).sort (·≤·)) a c t 
theorem on_line {L:Line} (g:Genuine L) (S:Level) (h:Point→SU2) (a:Segment→SU2) {x y:Point}
    (hx:x∈L) (hy:y∈L):let D:=chart L g
    rotate S h a (x,y)=Flux.all (virtualLevel D S) (profile D h) (virtual D a) (arc template (D.time x) (D.time y)):=by
  dsimp only;let D:=chart L g
  by_cases xy:x=y
  · subst y;rw [all_diagonal]
    change rotate S h a (x,x)=a (D.embed (D.time x),D.embed (D.time x))
    rw [D.embed_time _ hx];simp [rotate]
  · have eq:carrier x y=L:=carrier_selected D.support hx hy xy
    subst L;simp only [rotate,dif_neg xy];rfl
theorem virtual_rotate {L:Line} (g:Genuine L) (S:Level) (h:Point→SU2) (a:Segment→SU2) (s t:ℝ):
    let D:=chart L g
    virtual D (rotate S h a) (arc template s t)=Flux.all (virtualLevel D S) (profile D h) (virtual D a) (arc template s t):=by
  dsimp only;let D:=chart L g
  change rotate S h a (D.embed s,D.embed t)=_
  rw [on_line g S h a (D.mem_line s) (D.mem_line t)]
  rw [D.time_embed,D.time_embed]
theorem rotate_mul (S:Level) (h k:Point→SU2) (w:PL.Frames):
    rotate S h (rotate S k (PL.field w))=rotate S (fun x=>h x*k x) (PL.field w):=by
  funext e;by_cases same:e.1=e.2
  · simp [rotate,same]
  let g:=existsLine same;let D:=lineChart e same;let q:=request D e
  let H:=profile D h;let K:=profile D k;let S':=virtualLevel D S;let v:=vSeed D w
  let b:=virtual D (PL.field w);let B:=virtual D (rotate S k (PL.field w))
  have rel:Flux.Agree q B (Flux.all S' K b):=fun s _ t _=>virtual_rotate g S k _ s t
  have rel₂:Flux.Agree q (Flux.all S' K b) (Flux.all S' K (connection v)):=by
    intro s _ t _;exact Flux.all_agree S' K (template,s,t) (virtual_agrees D w _)
  simp only [rotate,dif_neg same]
  change Flux.all S' H B (.inr q)=Flux.all S' (fun p=>H p*K p) b (.inr q)
  rw [Flux.all_agree S' H q rel,Flux.all_agree S' H q rel₂,Flux.mul_field]
  exact (Flux.all_agree S' _ q (virtual_agrees D w q)).symm
theorem rotate_one (S:Level) (w:PL.Frames):rotate S (fun _=>1) (PL.field w)=PL.field w:=by
  funext e;by_cases same:e.1=e.2
  · simp [rotate,same]
  let D:=lineChart e same;let q:=request D e;let S':=virtualLevel D S;let v:=vSeed D w
  simp only [rotate,dif_neg same]
  change Flux.all S' (fun _=>1) (virtual D (PL.field w)) (.inr q)=PL.field w e
  rw [Flux.all_agree S' _ q (virtual_agrees D w q),Flux.one_field]
  change _=PL.field w e
  change (w (_,D.embed (D.time e.1)))⁻¹*w (_,D.embed (D.time e.2))=PL.field w e
  rw [D.embed_time _ (left_mem_affineSpan_pair ..),D.embed_time _ (right_mem_affineSpan_pair ..)]
  rfl
#print axioms on_line
#print axioms rotate_mul
#print axioms rotate_one
end LQG.Kinematics.Graph.Curved.GeneralSurface
