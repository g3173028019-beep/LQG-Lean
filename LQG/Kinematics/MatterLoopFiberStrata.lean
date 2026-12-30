import LQG.Kinematics.MatterTreeOpenSector
import LQG.Kinematics.MatterNoncommutingLoopFrame

/-! Exact local color content after both occupied fundamental sites have
been parallel-transported to the same graph root. The residual constraint
must act on all chord holonomies simultaneously. Which two-spin tensors
can occur at a fixed configuration? One channel at fully central data;
two at commuting but noncentral data; four at noncommuting compact data.
All the sufficiency witnesses are explicit global *polynomial* sections,
not distributions concentrated on a measure-zero orbit. This counts
fiber components, not the dimension of the graph Hilbert space. -/
namespace LQG.Kinematics.Matter.Loop
open TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u v
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K) {I:Type v}
def move (g:U s) (X:M K):M K:=(g.val.prod X).prod g.val.adj
theorem move_char (g:U s) (X:M K):move s g X=X ↔ g.val.prod X=X.prod g.val:=by
  constructor
  · intro e;have h:=congrArg (fun Z=>M.prod Z g.val) e
    simpa only [move,M.assoc,M.adj_left _ g.property.1,M.eyeR] using h
  · intro e;unfold move;rw [e,M.assoc,M.adj_right _ g.property.1,M.eyeR]
def encode (X:M K):M K:=X.prod eps
def decode (C:M K):M K:=C.prod (eps:M K).adj
theorem recover (X:M K):decode (encode X)=X:=by
  change (X.prod eps).prod (eps:M K).adj=X
  rw [M.assoc,M.adj_right, M.eyeR];dsimp [eps,M.det];grind
theorem restore (C:M K):encode (decode C)=C:=by
  change (C.prod (eps:M K).adj).prod eps=C
  rw [M.assoc,M.adj_left, M.eyeR];dsimp [eps,M.det];grind
theorem tensor (g:U s) (X:M K):encode (move s g X)=act s g g (encode X):=by
  have e:g.val.adj.prod eps=(eps:M K).prod (trans g.val):=by
    apply M.ext <;> dsimp [M.adj,M.prod,trans,eps] <;> grind
  unfold encode move act;rw [M.assoc _ g.val.adj eps,e];simp only [M.assoc]
def assign (g:U s) (A:I→U s):I→U s:=fun j=>g*A j*g⁻¹
def Equivariant (f:(I→U s)→M K):Prop:=∀g A,f (assign s g A)=move s g (f A)
def TensorLaw (F:(I→U s)→M K):Prop:=∀g A,F (assign s g A)=act s g g (F A)
theorem equivalence (F:(I→U s)→M K):TensorLaw s F ↔ Equivariant s (fun A=>decode (F A)):=by
  constructor
  · intro h g A;change decode (F _)=_
    rw [h,←restore (F A),←tensor,recover]
  · intro h g A
    have e:decode (F (assign s g A))=move s g (decode (F A)):=h g A
    rw [←restore (F (assign s g A)),e,tensor,restore]
def Allowed (A:I→U s) (X:M K):Prop:=∃F,TensorLaw s F ∧ F A=encode X
theorem allowed_iff (A:I→U s) (X:M K):
    Allowed s A X ↔ ∃f,Equivariant s f ∧ f A=X:=by
  constructor
  · rintro ⟨F,h,e⟩;exact ⟨_,(equivalence s F).mp h,by rw [e,recover]⟩
  · rintro ⟨f,h,e⟩;refine ⟨fun a=>encode (f a),?_,congrArg encode e⟩
    intro g a;change encode (f (assign s g a))=_;rw [h,tensor]
theorem commuting_gauge (g:U s) (A:I→U s) (h:∀j,g*A j=A j*g):assign s g A=A:=by
  funext j;unfold assign;rw [h j,assoc,inverseR,unitR]
theorem necessary (A:I→U s) {X:M K} (ok:Allowed s A X) (g:U s) (h:∀j,g*A j=A j*g):
    g.val.prod X=X.prod g.val:=by
  obtain ⟨f,l,r⟩:=(allowed_iff s A X).mp ok
  have t:=l g A;rw [commuting_gauge s g A h,r] at t;exact (move_char s g X).mp t.symm
private theorem move_scalar (g:U s) (k:K):move s g (scalar k)=scalar k:=
  (move_char s _ _).mpr (scalar_comm ..).symm
private theorem move_add (g:U s) (X Y:M K):move s g (X.add Y)=(move s g X).add (move s g Y):=by
  apply M.ext <;> dsimp [move,M.add,M.prod] <;> grind
private theorem move_scale (g:U s) (k:K) (X:M K):move s g (M.scale k X)=M.scale k (move s g X):=by
  apply M.ext <;> dsimp [move,M.scale,M.prod] <;> grind
private theorem move_mul (g:U s) (X Y:M K):move s g (X.prod Y)=(move s g X).prod (move s g Y):=by
  unfold move;simp only [M.assoc,←M.assoc g.val.adj g.val,M.adj_left _ g.property.1,M.eyeL]
theorem allowed_scalar (A:I→U s)(k:K):Allowed s A (scalar k):=by
  apply (allowed_iff s ..).mpr;exact ⟨fun _=>scalar k,fun g _=>(move_scalar s g k).symm,rfl⟩
theorem allowed_pencil (A:I→U s) (j:I) (a b:K):Allowed s A (pencil (A j).val a b):=by
  apply (allowed_iff s ..).mpr;refine ⟨fun T=>pencil (T j).val a b,?_,rfl⟩
  intro g T;dsimp only [pencil];rw [move_add,move_scalar,move_scale];rfl
theorem allowed_joint (A:I→U s) (i j:I) (w:Weights K):
    Allowed s A (realize (A i).val (A j).val w):=by
  apply (allowed_iff s ..).mpr;refine ⟨fun T=>realize (T i).val (T j).val w,?_,rfl⟩
  intro g T;dsimp only [realize];simp only [move_add,move_scalar,move_scale,move_mul];rfl
theorem central_fiber (A:I→U s) (atCenter:∀j,Central (A j).val) (X:M K):
    Allowed s A X ↔ Central X:=by
  constructor
  · intro h
    have fix (g:U s):act s g g (encode X)=encode X:=by
      rw [←tensor,(move_char s g X).mpr (necessary s A h g (fun j=>Subtype.ext (by
        change g.val.prod (A j).val=(A j).val.prod g.val;rw [atCenter j];exact (scalar_comm ..).symm)))]
    have seed:=(diagonal_fixed s (encode X)).mp fix
    have e:=congrArg decode seed;rw [recover] at e
    rw [e];apply (central_parts _).mpr
    dsimp [decode,eps,M.scale,M.prod,M.adj];grind
  · intro e;rw [e];exact allowed_scalar s A _
theorem torus_fiber (A:I→U s) (j:I) (nc:¬Central (A j).val)
    (all:∀i,A j*A i=A i*A j) (X:M K):
    Allowed s A X ↔ ∃a b:K,X=pencil (A j).val a b:=by
  constructor
  · intro h;exact centralizer nc (necessary s A h (A j) all)
  · rintro ⟨a,b,rfl⟩;exact allowed_pencil s A j a b
theorem nonabelian_fiber (pos:Positive s) (A:I→U s) (i j:I) (h:A i*A j≠A j*A i) (X:M K):Allowed s A X:=by
  obtain ⟨rebuild,_⟩:=compact_basis s pos (A i) (A j) h
  rw [←rebuild X];exact allowed_joint s A i j _
#print axioms equivalence
#print axioms central_fiber
#print axioms torus_fiber
#print axioms nonabelian_fiber
end LQG.Kinematics.Matter.Loop
