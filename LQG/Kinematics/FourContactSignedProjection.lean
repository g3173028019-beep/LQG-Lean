import LQG.Kinematics.KnotDihedralRealization
/-! Signed winding transport under a genuine carrierwise graph map.
If both monodromies are reversed, the fundamental SU(2) mixed Wilson
is unchanged; this fails for independent one-sided reversal. The four
actual shared positions force equal signs as soon as the two circle
pullbacks have the usual monotone degree ±1 lifts. Thus no additional
four-mark averaging is needed for those permutations beyond the
cyclic projection already computed. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles Rotation DeckStabilizer PetalOrientation
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {l r:R} (h:Radii l r)
def signedPull (F:Space R→Space R) (kp:keeps l r F) (s:Bool→Sense)
    (d:∀i,(CommonCycles.S (K l r)).Phase i→Int) (w:Bank l r):Bank l r:=
  fun i=>{
    hol:=fun x y n=>(w i).hol (lifted (K l r) F kp i x) (lifted (K l r) F kp i y) (act (s i) n+d i y-d i x)
    unit:=by intro x;cases a:s i <;> dsimp [act] <;> rw [show (0:Int)+d i x-d i x=0 by omega] <;> exact (w i).unit _
    glue:=by intro x y z n m;rw [(w i).glue];congr 1;cases s i <;> dsimp [act] <;> omega}
def shifted (s:Sense) (g:Spin R):Spin R:=match s with | .positive=>g | .negative=>g⁻¹
theorem visited (F:Space R→Space R) (kp:keeps l r F) (s:Bool→Sense)
    (d:∀i,(CommonCycles.S (K l r)).Phase i→Int) (w:Bank l r) (i:Bool) (p:Hit (K l r)):
    ((signedPull F kp s d w) i).monodromy (slot (K l r) i p)=
      shifted (s i) ((w i).monodromy (slot (K l r) i (liftHit (K l r) F kp p))):=by
  let x:=slot (K l r) i p
  let y:=lifted (K l r) F kp i x
  change (w i).hol y y (act (s i) 1+d i x-d i x)=shifted (s i) ((w i).monodromy y)
  rw [show act (s i) 1+d i x-d i x=act (s i) 1 by omega]
  cases s i
  · rfl
  · exact ((w i).reverse y y 1).symm
theorem simultaneous (s:Sense) (g k:Spin R):
    (shifted s g*shifted s k).val.tr=(g*k).val.tr:=by
  cases s
  · rfl
  · change (g⁻¹*k⁻¹).val.tr=(g*k).val.tr
    rw [←inv_mul k g];change (k*g).val.tr=(g*k).val.tr;exact Q.tr_cyclic ..
theorem signed_read (F:Space R→Space R) (kp:keeps l r F) (s:Bool→Sense) (same:s false=s true)
    (d:∀i,(CommonCycles.S (K l r)).Phase i→Int) (w:Bank l r) (p:Hit (K l r)):
    mixedTrace (K l r) (signedPull F kp s d w) p=mixedTrace (K l r) w (liftHit (K l r) F kp p):=by
  unfold mixedTrace;rw [visited,visited,same,simultaneous]
theorem mean_dihedral (f:Mark→R) (s:Sense) (base:Mark):fourMean (f ∘ image s base)=fourMean f:=by
  cases s <;> cases base
  · change (f .E+f .N+f .W+f .S)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .N+f .W+f .S+f .E)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .W+f .S+f .E+f .N)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .S+f .E+f .N+f .W)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .E+f .S+f .W+f .N)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .N+f .E+f .S+f .W)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .W+f .N+f .E+f .S)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
  · change (f .S+f .W+f .N+f .E)*(4:R)⁻¹=(f .E+f .N+f .W+f .S)*(4:R)⁻¹;grind
theorem full_mark_projection (F:Space R→Space R) (kp:keeps l r F) (s:Bool→Sense)
    (a:Teeth (s false)) (b:Teeth (s true)) (joint:DeckStabilizer.joint a b)
    (marks:∀j,F (location l r j)=location l r (DeckStabilizer.decode (a.atTurn (encode j))))
    (d:∀i,(CommonCycles.S (K l r)).Phase i→Int) (w:Bank l r):
    averaged h (signedPull F kp s d w)=averaged h w:=by
  have ⟨signs,perm⟩:=induced a b joint
  let start:=DeckStabilizer.decode (a.atTurn 0)
  have per (j:Mark):liftHit (K l r) F kp (marked h j)=marked h (image (s false) start j):=by
    apply Subtype.ext;change F (touch h A B (vertex j)).val=(touch h A B (vertex _)).val
    rw [four_sites h,four_sites h,marks,perm]
  have read:(atSite h (signedPull F kp s d w))=(atSite h w ∘ image (s false) start):=by
    funext j;unfold atSite;rw [signed_read F kp s signs d w,per];rfl
  unfold averaged;rw [read,mean_dihedral]
#print axioms signed_read
#print axioms full_mark_projection
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
