import LQG.Geometry.CutVectorSelection
/-! Transfer from the actual spin-vector commutators to Casimir matrix
elements. Every prefix and every source generator is transported; the
target and source eigenvalue hypotheses are not quietly applied to
unrelated vectors. -/
namespace LQG.Geometry.CutCasimirTransport
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.CutVectorSelection
variable {R S:Type} [CommRing R]
abbrev Wave (S R:Type):=S→R
abbrev Single (S R:Type):=Wave S R→Wave S R
abbrev Trio (S R:Type):=Axis→Single S R
def mix (x y:R) (f g:Wave S R):Wave S R:=fun s=>x*f s+y*g s
def lin (Q:Single S R):=∀(x y:R)(f g:Wave S R),Q (mix x y f g)=mix x y (Q f) (Q g)
def add (f g:Wave S R):Wave S R:=fun s=>f s+g s
def sm (c:R) (f:Wave S R):Wave S R:=fun s=>c*f s
def sub (f g:Wave S R):Wave S R:=fun s=>f s-g s
def triple (f g h:Wave S R):Wave S R:=add (add f g) h

theorem map_add (Q:Single S R) (H:lin Q) (f g:Wave S R):Q (add f g)=add (Q f) (Q g) := by
 have z:mix 1 1 f g=add f g:=by funext s;unfold mix add;grind
 rw [←z,H];funext s;unfold mix add;grind
theorem map_sm (Q:Single S R) (H:lin Q) (c:R) (f:Wave S R):Q (sm c f)=sm c (Q f) := by
 have z:mix c 0 f f=sm c f:=by funext s;unfold mix sm;grind
 rw [←z,H];funext s;unfold mix sm;grind
theorem map_sub (Q:Single S R) (H:lin Q) (f g:Wave S R):Q (sub f g)=sub (Q f) (Q g) := by
 have z:mix 1 (-1) f g=sub f g:=by funext s;unfold mix sub;grind
 rw [←z,H];funext s;unfold mix sub;grind

def alt (T:Trio S R):Axis→Axis→Single S R
 | .x,.y,f=>T .z f | .y,.z,f=>T .x f | .z,.x,f=>T .y f
 | .y,.x,f=>sm (-1) (T .z f) | .z,.y,f=>sm (-1) (T .x f) | .x,.z,f=>sm (-1) (T .y f)
 | _,_,_=>fun _=>0
def Cov (i:R) (J T:Trio S R):=∀a b f,
 J a (T b f)=add (T b (J a f)) (sm i (alt T a b f))
def same:Axis→Axis→Bool | .x,.x|.y,.y|.z,.z=>true | _,_=>false
def sq (J:Trio S R) (a:Axis) (f:Wave S R):=J a (J a f)
def cas (J:Trio S R) (f:Wave S R):=triple (sq J .x f) (sq J .y f) (sq J .z f)
def bend (i:R) (J T:Trio S R) (a:Axis) (f:Wave S R):Wave S R:=
 sm i (sub (T (cyc a) (J (prev a) f)) (T (prev a) (J (cyc a) f)))

theorem lin_zero (Q:Single S R) (H:lin Q) (f:Wave S R):Q (fun _=>0)=fun _=>0 := by
 have z:sm 0 f=fun _=>0:=by funext s;unfold sm;grind
 rw [←z,map_sm Q H];funext s;unfold sm;grind

/-- Commuting a single source axis twice past the inserted component.
The diagonal +T term at different axes is the spin-one Casimir, not
an ordering choice that can be omitted. -/
theorem twice (i:R) (hi:i*i= -1) (J T:Trio S R) (L:∀k,lin (J k)) (C:Cov i J T)
 (a b:Axis) (f:Wave S R) (s:S):
 sq J a (T b f) s-T b (sq J a f) s=
 2*i*alt T a b (J a f) s+(if same a b then 0 else T b f s) := by
 have e:=congrArg (fun u=>J a u s) (C a b f)
 have ee:=congrFun (C a b (J a f)) s
 rw [map_add _ (L a),map_sm _ (L a)] at e
 have ar:=congrFun (C a (cyc a) f) s;have br:=congrFun (C a (prev a) f) s
 cases a <;> cases b <;>
  simp only [alt,cyc,prev,map_sm _ (L _),lin_zero _ (L _) f,add,sm,sq,same] at * <;> first | grind | (trace_state; fail "inspect")

theorem cas_vector (i:R) (hi:i*i= -1) (J T:Trio S R) (L:∀k,lin (J k))
 (M:∀k,lin (T k)) (C:Cov i J T) (a:Axis) (f:Wave S R):
 cas J (T a f)=add (T a (cas J f)) (sm 2 (add (T a f) (bend i J T a f))) := by
 funext s
 have x:=twice i hi J T L C .x a f s;have y:=twice i hi J T L C .y a f s
 have z:=twice i hi J T L C .z a f s
 cases a <;> simp only [cas,triple,bend,cyc,prev,alt,same,map_add _ (M _),sub,sm,add] at * <;> grind

theorem comm_cas (i:R) (hi:i*i= -1) (J:Trio S R) (L:∀a,lin (J a)) (C:Cov i J J)
 (a:Axis) (f:Wave S R):cas J (J a f)=J a (cas J f) := by
 have e:=cas_vector i hi J J L L C a f
 have t:=C (cyc a) (prev a) f
 funext s;have z:=congrFun e s;have v:=congrFun t s
 cases a <;> simp only [bend,cyc,prev,alt,sm,sub,add] at * <;> grind

def words (J:Trio S R):Wd→Single S R
 | [],f=>f
 | a::p,f=>J a (words J p f)
theorem word_lin (J:Trio S R) (H:∀k,lin (J k)) (v:Wd):lin (words J v) := by
 induction v with
 | nil=>intro a b f g;rfl
 | cons a vs ih=>intro x y f g;simp only [words,ih x y,H a x y]

theorem comm_word (i:R) (hi:i*i= -1) (J:Trio S R) (L:∀a,lin (J a)) (C:Cov i J J)
 (v:Wd) (f:Wave S R):cas J (words J v f)=words J v (cas J f) := by
 induction v with
 | nil=>rfl
 | cons a t ih=>rw [words,comm_cas i hi J L C,ih,words]

#print axioms cas_vector
#print axioms comm_word
end LQG.Geometry.CutCasimirTransport
