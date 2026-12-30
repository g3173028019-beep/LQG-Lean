import LQG.Kinematics.PolymerMatterMarkedVertex
/-! Canonical charge/spectator separation on the actual marked graph-
diffeomorphism quotient. No choice of representative for orbit kets and
no product Hilbert-space ansatz is needed. -/
namespace LQG.Kinematics.Polymer
open Lean.Grind
variable {X K:Type} [DecidableEq X] [CommRing K]
variable (p:X)(m:Motion X→Prop)
theorem compose_vertex (a b:K)(o:Orbit p m K):vertexShift p m a (vertexShift p m b o)=
 vertexShift p m (a+b) o:=by
 induction o using Quot.inductionOn with | h q=>
  change Quot.mk _ (pointShift p a (pointShift p b q))=Quot.mk _ (pointShift p (a+b) q)
  rw [shift_add]
theorem no_vertex_shift (o:Orbit p m K):vertexShift p m (0:K) o=o:=by
 induction o using Quot.inductionOn with | h q=>
  change Quot.mk _ (pointShift p 0 q)=Quot.mk _ q
  rw [shift_zero]
abbrev Spectator:= {o:Orbit p m K // tag p m o=0}
def center (o:Orbit p m K):Spectator (K:=K) p m:=
 ⟨vertexShift p m (-(tag p m o)) o,by rw [vertex_tag];grind⟩
theorem center_shift (a:K)(o:Orbit p m K):center p m (vertexShift p m a o)=center p m o:=by
 apply Subtype.ext;dsimp [center];rw [vertex_tag,compose_vertex];congr 1 <;> grind
def split (o:Orbit p m K):K × Spectator (K:=K) p m:=(tag p m o,center p m o)
def join (z:K × Spectator (K:=K) p m):Orbit p m K:=vertexShift p m z.1 z.2.val
theorem recover (o:Orbit p m K):join p m (split p m o)=o:=by
 dsimp [join,split,center];rw [compose_vertex,show tag p m o + -tag p m o=0 from by grind,no_vertex_shift]
theorem all_fibers (z:K × Spectator (K:=K) p m):split p m (join p m z)=z:=by
 obtain ⟨a,⟨o,q⟩⟩:=z;apply Prod.ext
 · dsimp [split,join];rw [vertex_tag,q];grind
 · change center p m (vertexShift p m a o)=_;rw [center_shift];apply Subtype.ext
   change vertexShift p m (-(tag p m o)) o=o;rw [q,show -(0:K)=0 from by grind,no_vertex_shift]
theorem action_factors (a:K)(o:Orbit p m K):
 split p m (vertexShift p m a o)=((split p m o).1+a,(split p m o).2):=by
 apply Prod.ext
 · exact vertex_tag p m a o
 · exact congrArg Subtype.val (center_shift p m a o) |> Subtype.ext
#print axioms recover
#print axioms all_fibers
#print axioms action_factors
end LQG.Kinematics.Polymer
