import LQG.Kinematics.SharedVertexWilsonSpectrum
/-! An orientation-preserving reparametrization has an integer change
of reference lift at each vertex. Spatial winding-word pullback includes
those seam jumps. A WHOLE oriented once-round loop, hence every product
of those loops at one spatial crossing, is independent of this change.
This does not assert that arbitrary maps preserve the analytic atlas. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
open Laws PetalOrientation
universe u v
variable {P:Type v} (K:Bool→P→Prop) (F:P→P) (maps:∀i p,K i p→K i (F p))
def lifted (i:Bool) (x:(S K).Phase i):(S K).Phase i:=⟨F x.val,maps i x.val x.property⟩
def liftHit (p:Hit K):Hit K:=⟨F p.val,maps false _ p.property.1,maps true _ p.property.2⟩
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
def spatialPull (δ:∀i,(S K).Phase i→Int) (A:Fields (G:=G) (S K)):Fields (G:=G) (S K):=
  fun i=>{
    hol:=fun x y n=>(A i).hol (lifted K F maps i x) (lifted K F maps i y) (n+δ i y-δ i x)
    unit:=fun x=>by rw [show 0+δ i x-δ i x=0 by omega,(A i).unit]
    glue:=fun x y z n m=>by
      rw [(A i).glue];congr 1;omega}
theorem observed_loop (δ:∀i,(S K).Phase i→Int) (A:Fields (G:=G) (S K)) (p:Hit K) (i:Bool):
    (spatialPull K F maps δ A i).monodromy (slot K i p)=
      (A i).monodromy (slot K i (liftHit K F maps p)):=by
  change (A i).hol _ _ (1+δ i (slot K i p)-δ i (slot K i p))=_
  rw [show 1+δ i (slot K i p)-δ i (slot K i p)=1 by omega];rfl
theorem gauge_respected (δ:∀i,(S K).Phase i→Int) (A B:Fields (G:=G) (S K)) (eq:Spatial (S K) A B):
    Spatial (S K) (spatialPull K F maps δ A) (spatialPull K F maps δ B):=by
  obtain ⟨g,e⟩:=eq
  refine ⟨g ∘ F,fun i x y n=>?_⟩
  exact e i (lifted K F maps i x) (lifted K F maps i y) _
theorem transport_readout {R:Type u} [Lean.Grind.CommRing R] (δ:∀i,(S K).Phase i→Int)
    (A:Fields (G:=Spin R) (S K)) (p:Hit K):
    mixedTrace K (spatialPull K F maps δ A) p=mixedTrace K A (liftHit K F maps p):=by
  unfold mixedTrace;rw [observed_loop,observed_loop]
#print axioms gauge_respected
#print axioms transport_readout
end LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
