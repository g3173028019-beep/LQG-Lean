import LQG.Kinematics.PolymerBipyramidOrientationReference
/-! The full moved-charge *amplitudes*, not only their summed variance,
transform with the two proper spatial generators. Consequently a
rigged reference-plus-shape input stays invariant after heralding. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
open Lean.Grind Matter
variable {C K X:Type} [CommRing C] [CommRing K] [DecidableEq X]
def rb:Bond5→Bond5
 | .ab=>.bc | .ac=>.ab | .bc=>.ac | .an=>.bn | .bn=>.cn | .cn=>.an | .as_=>.bs | .bs=>.cs | .cs=>.as_
def fb:Bond5→Bond5
 | .ab=>.ac | .ac=>.ab | .bc=>.bc | .an=>.as_ | .bn=>.cs | .cn=>.bs | .as_=>.an | .bs=>.cn | .cs=>.bn
def rd (i:Orient):Orient:=(rb i.1,if i.1=.ac ∨ i.1=.bc then !i.2 else i.2)
def fd (i:Orient):Orient:=(fb i.1,if i.1=.bc then !i.2 else i.2)
theorem rotate_ends (i:Orient):fstpt (rd i)=cyc (fstpt i) ∧ sndpt (rd i)=cyc (sndpt i):=by
 obtain ⟨b,t⟩:=i;cases b <;> cases t <;> decide
theorem flip_ends (i:Orient):fstpt (fd i)=inv (fstpt i) ∧ sndpt (fd i)=inv (sndpt i):=by
 obtain ⟨b,t⟩:=i;cases b <;> cases t <;> decide
theorem cov (b:Bond5)(q:Q C):
 rotQ (weights q b)=weights (rotQ q) (rb b) ∧ flipQ (weights q b)=weights (flipQ q) (fb b):=by
 cases b <;> (unfold flipQ;simp only [rot_mat,flip_mat]) <;> constructor <;> apply Q.ext <;>
 dsimp [weights,rb,fb,plusQ,timesQ,lAct,rAct,transQ,channels] <;> grind
theorem transport (g:Motion X)(p:X)(t:K)(c:Charge X K):
 carry g (pointShift p t c)=pointShift (g.go p) t (carry g c):=by
 apply Charge.ext;intro x;by_cases h:x=g.go p
 · subst x;simp [carry,pointShift,g.left]
 · have n:g.back x≠p:=by
     intro q;apply h;rw [←q,g.right]
   simp [carry,pointShift,h,n]
def moved (t:K)(i:Orient):Charge Site K:=pointShift (sndpt i) t (pointShift (fstpt i) (-t) empty)
theorem cov_charge (t:K)(i:Orient):
 carry rotSite (moved t i)=moved t (rd i) ∧ carry flipSite (moved t i)=moved t (fd i):=by
 have h (g:Motion Site):carry g (empty:Charge Site K)=empty:=by apply Charge.ext;intro x;rfl
 unfold moved;rw [transport,transport,h,transport,transport,h]
 rw [(rotate_ends i).1,(rotate_ends i).2,(flip_ends i).1,(flip_ends i).2];constructor <;> rfl
#print axioms cov
#print axioms cov_charge
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
