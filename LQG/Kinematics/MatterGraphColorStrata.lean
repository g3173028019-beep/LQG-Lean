import LQG.Kinematics.MatterLoopFiberStrata

/-! Link the orbit-level color calculation to *actual unreduced graph
wave functions*, with representation matrices at their original sites.
No claim that a pointwise fiber is by itself an L² observable. -/
namespace LQG.Kinematics.Matter.GraphReduction
open TwoPetal PetalOrientation ClosedCarrier ClosedCarrier.Laws
universe u v w
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K)
variable {V:Type v} {E:Type w} {Γ:Graph V E} {r:V} (T:Tree Γ r)
def atRoot (x y:V) (F:(E→U s)→M K) (A:E→U s):M K:=
  act s (frame T A x) (frame T A y) (F A)
def CanRead (x y:V) (A:E→U s) (X:M K):Prop:=
  ∃F,Physical (Γ:=Γ) (doubletAction s x y) F ∧ atRoot s T x y F A=Loop.encode X
theorem undress (x y:V) (F:(E→U s)→M K) (hf:Physical (Γ:=Γ) (doubletAction s x y) F) (A:E→U s):
    atRoot s T x y F A=restrict T F (readCycles T A):=by
  have eq:=hf (frame T A) A
  change F (fix T A)=atRoot s T x y F A at eq
  rw [←eq,restrict,slice]
theorem reads_iff (x y:V) (A:E→U s) (X:M K):
    CanRead s T x y A X ↔ Loop.Allowed s (readCycles T A) X:=by
  constructor
  · rintro ⟨F,h,e⟩
    refine ⟨restrict T F,restricted_physical T _ h,?_⟩
    rw [←undress s T x y F h];exact e
  · rintro ⟨f,h,e⟩
    let M:=doubletAction s x y
    have h':Residual T M f:=h
    have pass:=dressed_physical T M h'
    refine ⟨dress T M f,pass,?_⟩
    rw [undress s T x y _ pass,restrict_dress];exact e
theorem all_chords_scalar (x y:V) (A:E→U s) (h:∀j,Central (readCycles T A j).val) (X:M K):
    CanRead s T x y A X ↔ Central X:=by rw [reads_iff,Loop.central_fiber s _ h]
theorem reducible_chords (x y:V) (A:E→U s) (j:Chord T)
    (nj:¬Central (readCycles T A j).val) (ab:∀i,readCycles T A j*readCycles T A i=readCycles T A i*readCycles T A j) (X:M K):
    CanRead s T x y A X ↔ ∃a b:K,X=pencil (readCycles T A j).val a b:=by
  rw [reads_iff,Loop.torus_fiber s _ j nj ab]
theorem noncommuting_chords (pos:Positive s) (x y:V) (A:E→U s) (i j:Chord T)
    (nc:readCycles T A i*readCycles T A j≠readCycles T A j*readCycles T A i) (X:M K):CanRead s T x y A X:=
  (reads_iff s T x y A X).mpr (Loop.nonabelian_fiber s pos _ i j nc X)
#print axioms reads_iff
#print axioms noncommuting_chords
end LQG.Kinematics.Matter.GraphReduction
