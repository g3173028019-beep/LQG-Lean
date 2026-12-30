import LQG.Kinematics.PolymerWilsonMovedSubarc
import LQG.Kinematics.PolymerWilsonSliceSpectrum
/-! Keep all coherences among the eight occupation patterns of the
three crossed returns: moving one geometric arc is a two-copy Haar
calculation, not deletion of the other occupied edges or a classical
independence assumption about their spin state. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy
open Lean.Grind
open Fund (Haar)
open Flux (Port)
open LQG.Kinematics.Matter.Detours.Rig
open LQG.Kinematics.Polymer.Window.Weyl (one_site)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Slot (R:Type) [CommRing R] where
 m:Bool
 b:Bool
 c:Bool
 u:Spin R
 v:Spin R
def accept (S:Slot R):Bool:=if S.m then !S.b && !S.c else S.b==S.c
def integral (M:Haar R)(j:Choice):List (Slot R)→R→R
 | [],a=>a
 | S::ss,a=>if S.m then
   M.I (fun x=>M.I (fun y=>integral M j ss (weighted j S.v S.c (weighted j S.u S.b a x) y)))
  else M.I (fun x=>integral M j ss (power j S.u S.b S.c a x))
theorem product_law (M:Haar R)(j:Choice)(ss:List (Slot R))(a:R):
 integral M j ss a=(if ss.all accept then a else 0):=by
 induction ss generalizing a with
 | nil=>rfl
 | cons S ss ih=>
  cases tail:ss.all accept
  · cases m:S.m <;> simp [integral,ih,tail,m,M.norm]
  · cases m:S.m
    · simp [integral,ih,tail,m,same_mode,accept]
    · simp only [integral,m,ih,tail,ite_true,List.all_cons,Bool.and_true,disjoint_mode]
      cases b:S.b <;> cases c:S.c <;> simp [accept,m,b,c]
structure Pattern where
 a:Bool
 b:Bool
 c:Bool
 deriving DecidableEq
def use (q:Pattern):Port→Bool | .a=>q.a | .b=>q.b | .c=>q.c
def mask (q:Pattern):Option Port→Bool | none=>true | some p=> !(use q p)
def moved:Option Port→Port→Bool | none,_=>false | some p,k=>p==k
def three (m:Option Port)(q r:Pattern)(u v:Port→Spin R):List (Slot R):=
 [⟨moved m .a,q.a,r.a,u .a,v .a⟩,⟨moved m .b,q.b,r.b,u .b,v .b⟩,⟨moved m .c,q.c,r.c,u .c,v .c⟩]
theorem basis_match (m:Option Port)(q r:Pattern)(u v:Port→Spin R):
 (three m q r u v).all accept=true ↔ q=r ∧ mask q m=true:=by
 obtain ⟨a,b,c⟩:=q;obtain ⟨d,e,f⟩:=r
 cases m with
 | none=>simp [three,moved,accept,mask] <;> grind
 | some p=>cases p <;> simp [three,moved,accept,mask,use] <;> grind
def reProd (x y:Z R):R:=x.re*y.re+x.im*y.im
def packet (M:Haar R)(j:Choice)(m:Option Port)(L:List Pattern)(u v:Port→Spin R)(z:Pattern→Z R):R:=
 fold L fun q=>fold L fun r=>integral M j (three m q r u v) (reProd (z q) (z r))
theorem spectrum (M:Haar R)(j:Choice)(m:Option Port)(L:List Pattern)(u v:Port→Spin R)(z:Pattern→Z R)
 (nd:L.Nodup):packet M j m L u v z=fold L (fun q=>if mask q m then coefNorm (z q) else 0):=by
 unfold packet
 apply congr_fold;intro q mem
 rw [congr_fold L _ (fun r=>if q=r then (if mask q m then reProd (z q) (z r) else 0) else 0) (by
   intro r _;rw [product_law];by_cases h:q=r
   · subst r;cases cut:mask q m
     · have bad:(three m q q u v).all accept≠true:=by intro v;have k:=(basis_match m q q u _).mp v;rw [cut] at k;exact Bool.noConfusion k.2
       simp [bad,cut]
     · have ok:=(basis_match m q q u v).mpr ⟨rfl,cut⟩;simp [ok,cut]
   · have bad:(three m q r u v).all accept≠true:=by intro v;exact h ((basis_match m q r u _).mp v).1
     simp [h,bad])]
 rw [one_site L nd q _,if_pos mem];rfl
#print axioms product_law
#print axioms spectrum
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy
