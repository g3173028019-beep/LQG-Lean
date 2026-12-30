import LQG.Kinematics.PolymerBipyramidRiggingSign
/-! A genuine one-excitation polymer orientation reference restores
states under the six proper bipyramid symmetries. It need not mark all
five vertices individually, and is not the scalar used in the test. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
open Lean.Grind Matter
variable {K C:Type} [CommRing K] [CommRing C]
def rotSite:Motion Site:=⟨cyc,fun p=>cyc (cyc p),by intro p;cases p <;> rfl,by intro p;cases p <;> rfl⟩
def flipSite:Motion Site:=⟨inv,inv,by intro p;cases p <;> rfl,by intro p;cases p <;> rfl⟩
def apex (b:Bool):Site:=if b then .south else .north
def rodTag (t:K)(b:Bool):Charge Site K:=pointShift (apex b) t empty
theorem tags_separate (t:K)(nz:t≠0):rodTag t false≠rodTag t true:=by
 intro eq;have z:=congrArg (fun p:Charge Site K=>p.atSite .north) eq
 dsimp [rodTag,apex,pointShift,empty] at z;apply nz;grind
theorem spectral_ref (t:K)(b:Bool):
 carry rotSite (rodTag t b)=rodTag t b ∧ carry flipSite (rodTag t b)=rodTag t (!b):=by
 constructor <;> apply Charge.ext <;> intro a <;> cases a <;> cases b <;> rfl
def rod (q:Q C):Q C×Q C:=(q,timesQ (-1) q)
def rRot (z:Q C×Q C):Q C×Q C:=(rotQ z.1,rotQ z.2)
def rFlip (z:Q C×Q C):Q C×Q C:=(flipQ z.2,flipQ z.1)
theorem rot_scale (k:C)(q:Q C):rotQ (timesQ k q)=timesQ k (rotQ q):=by
 rw [rot_mat,rot_mat];apply Q.ext <;> dsimp [timesQ] <;> grind
theorem signed_ref (q:Q C)(h:rotQ q=q):flipQ q=timesQ (-1) q:=by
 have p:=(rot_fixed q).mp h;unfold flipQ;rw [flip_mat];apply Q.ext <;> dsimp [timesQ] <;> grind
theorem flip_scale (k:C)(q:Q C):flipQ (timesQ k q)=timesQ k (flipQ q):=by
 unfold flipQ;rw [flip_mat,flip_mat];apply Q.ext <;> dsimp [timesQ] <;> grind
/-- Full invariant subspace with this reference: arbitrary cyclically
fixed shape times the *odd* two-apex spectator, not an assumed pin. -/
theorem reference_exact (z:Q C×Q C):rRot z=z ∧ rFlip z=z ↔ rotQ z.1=z.1 ∧ z=rod z.1:=by
 constructor
 · rintro ⟨h,k⟩;have a:=congrArg Prod.fst h;have b:=congrArg Prod.snd k
   change rotQ z.1=z.1 at a;change flipQ z.1=z.2 at b;rw [signed_ref z.1 a] at b
   exact ⟨a,Prod.ext rfl b.symm⟩
 · rintro ⟨h,k⟩
   have d:z.2=timesQ (-1) z.1:=congrArg Prod.snd k
   have j:=signed_ref z.1 h;constructor <;> apply Prod.ext
   · exact h
   · change rotQ z.2=z.2;rw [d,rot_scale,h]
   · change flipQ z.2=z.1;rw [d,flip_scale,j];apply Q.ext <;> dsimp [timesQ] <;> grind
   · change flipQ z.1=z.2;rw [j,d]
theorem cyclic_extrema (l h:C):rotQ (synth l 0 0 h)=synth l 0 0 h:=by
 apply (rot_fixed _).mpr;dsimp [synth];grind
theorem complete_cyclic (q:Q C)(h:rotQ q=q):timesQ 2 q=synth (q.ba-q.ab) 0 0 q.aa:=by
 have r:=(rot_fixed q).mp h;apply Q.ext <;> dsimp [timesQ,synth] <;> grind
/-- The gravity-only pair response operator respects both spatial
generators; what is averaged is the whole geometry-plus-reference. -/
theorem response_covariant (q:Q C):
 responseOp (rotQ q)=rotQ (responseOp q) ∧ responseOp (flipQ q)=flipQ (responseOp q):=by
 unfold responseOp flipQ;simp only [rot_mat,flip_mat,actual_matrix]
 constructor <;> apply Q.ext <;> dsimp [timesQ,plusQ] <;> grind
#print axioms spectral_ref
#print axioms reference_exact
#print axioms complete_cyclic
#print axioms response_covariant
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
