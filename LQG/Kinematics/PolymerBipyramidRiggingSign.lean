import LQG.Kinematics.PolymerBipyramidAmbientRotations
import LQG.Kinematics.PolymerNeighborHeraldedReadout
/-! Actual open six-boundary-leg spin network under the proper bipyramid
flip. The shared j=1/2 edge reverses, producing the sign missing from a
bare exchange of the abstract two-node shape factors. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
open Lean.Grind Matter TwoPetal
variable {C:Type} [CommRing C]
def bareFlip (q:Q C):Q C:=transQ (exch false .bc (exch true .bc q))
def flipQ (q:Q C):Q C:=timesQ (-1) (bareFlip q)
def rotQ (q:Q C):Q C:=exch false .ab (exch true .ab (exch false .bc (exch true .bc q)))
def node (q:Q C)(i j k a b c m n:Bool):C:=pairKet q i j k m a b c n
def wave (s:Scalars C)(q:Q C)(i j k a b c:Bool)(g:U s):C:=link s (node q i j k a b c) g
theorem axis_flip (z:C):flip (Tetra.V.mk 0 0 z)=Tetra.V.mk 0 0 (-z):=by
 apply Tetra.V.ext <;> dsimp [flip] <;> grind
theorem shared_sign (s:Scalars C)(g:U s)(m n:Bool):
 entry (line s g⁻¹) m n= -entry (line s g) n m:=by
 change entry (g.val.adj.prod eps) m n= -entry (g.val.prod eps) n m
 cases m <;> cases n <;> dsimp [entry,eps,M.prod,M.adj] <;> grind
theorem port_flip (s:Scalars C)(p:Port C)(g:U s):link s p g⁻¹= -link s (fun m n=>p n m) g:=by
 dsimp only [link,sumb];simp only [shared_sign];grind
theorem woven_scale (z:C)(q:Q C)(i j k m a b c n:Bool):
 pairKet (timesQ z q) i j k m a b c n=z*pairKet q i j k m a b c n:=by
 dsimp [timesQ,pairKet,ket];grind
theorem bare_woven (q:Q C)(i j k m a b c n:Bool):
 pairKet (bareFlip q) i j k m a b c n=pairKet q a c b n i k j m:=by
 calc _=pairKet (exch false .bc (exch true .bc q)) a b c n i j k m:=(transpose_pair _ ..).symm
      _=pairKet (exch true .bc q) a c b n i j k m:=(mag_left .bc _ ..).symm
      _=pairKet q a c b n i k j m:=(mag_right .bc _ ..).symm
theorem rot_woven (q:Q C)(i j k m a b c n:Bool):
 pairKet (rotQ q) i j k m a b c n=pairKet q j k i m b c a n:=by
 unfold rotQ;rw [←mag_left];change pairKet (exch true .ab _) j i k m a b c n=_
 rw [←mag_right];change pairKet (exch false .bc _) j i k m b a c n=_
 rw [←mag_left];change pairKet (exch true .bc _) j k i m b a c n=_
 rw [←mag_right];rfl
theorem proper_curve (s:Scalars C)(q:Q C)(i j k a b c:Bool)(g:U s):
 wave s q a c b i k j g⁻¹=wave s (flipQ q) i j k a b c g:=by
 unfold wave;rw [port_flip];dsimp only [link,sumb,node,flipQ]
 simp only [woven_scale,bare_woven];grind
theorem cyclic_curve (s:Scalars C)(q:Q C)(i j k a b c:Bool)(g:U s):
 wave s (rotQ q) i j k a b c g=wave s q j k i b c a g:=by
 dsimp only [wave,link,sumb,node];simp only [rot_woven]
theorem rot_mat (q:Q C):rotQ q=⟨q.aa+q.ab+q.ba+q.bb,-q.aa-q.ba,-q.aa-q.ab,q.aa⟩:=by
 apply Q.ext <;> dsimp [rotQ,exch,exchL,transQ,transChannels] <;> grind
theorem flip_mat (q:Q C):bareFlip q=⟨q.bb,q.ab,q.ba,q.aa⟩:=by
 apply Q.ext <;> rfl
theorem rot_fixed (q:Q C):rotQ q=q ↔ q.bb=q.aa ∧ q.aa+q.ab+q.ba=0:=by
 rw [rot_mat];constructor
 · intro h;have a:=congrArg Q.aa h;have d:=congrArg Q.bb h;dsimp at a d;grind
 · intro h;apply Q.ext <;> dsimp <;> grind
def cycSum (q:Q C):Q C:=plusQ q (plusQ (rotQ q) (rotQ (rotQ q)))
/-- No unreferenced state in this spin and open-boundary sector survives
the six orientation-preserving isometries, with scalar vacuum unchanged. -/
theorem projected_zero (q:Q C):cycSum (plusQ q (flipQ q))=Herald.zeroQ:=by
 unfold cycSum flipQ;rw [flip_mat];simp only [rot_mat]
 apply Q.ext <;> dsimp [plusQ,timesQ,Herald.zeroQ] <;> grind
#print axioms proper_curve
#print axioms cyclic_curve
#print axioms projected_zero
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
