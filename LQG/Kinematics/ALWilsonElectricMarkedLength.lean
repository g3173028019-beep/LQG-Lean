import LQG.Kinematics.WilsonTwoPetalMatrix
/-! Highest multispin component of an arbitrary reduced cyclic
fundamental Wilson. Actual determinant-one 2x2 edge matrices with
consistent inverses realize the leading nonzero coefficient;
immediate reversals, including the cyclic seam, are the only
forbidden flag joins. The spectral edges of two physical spin
readouts extract the traversed electric metric length. -/
namespace LQG.Kinematics.WilsonElectricLength
open Lean.Grind
open LQG.Kinematics.TwoPetal (M)
variable {R:Type}[Field R]
/-- |(1,a)><(-b,1)|, with characteristic half-edge flags. -/
def ray (a b:R):M R:=⟨-b,1,-a*b,a⟩
def lower (R:Type)[Field R]:M R:=⟨0,0,-1,0⟩
def boost (a b t:R):M R:=(M.scale t (ray a b)).add (M.scale (1/t) (lower R))
theorem actual_sl (a b t:R)(h:t≠0):(boost a b t).det=1:=by
 dsimp [boost,ray,lower,M.det,M.scale,M.add];grind
theorem actual_inverse (a b t:R):(boost a b t).adj=M.scale (-1) (boost b a t):=by
 apply M.ext <;>dsimp [boost,ray,lower,M.adj,M.scale,M.add] <;>grind
theorem scaled (a b t:R)(h:t≠0):
 M.scale (1/t) (boost a b t)=(ray a b).add (M.scale ((1/t)^2) (lower R)):=by
 have e:(1/t)*t=1:=by grind
 apply M.ext <;>dsimp [boost,ray,lower,M.scale,M.add] <;>grind
theorem join (a b c d:R):
 (ray a b).prod (ray c d)=M.scale (c-b) (ray a d):=by
 apply M.ext <;>dsimp [ray,M.prod,M.scale] <;>grind
theorem line (a:R)(m n:M R):(M.scale a m).prod n=M.scale a (m.prod n):=by
 apply M.ext <;>dsimp [M.scale,M.prod] <;>grind
theorem tr_scale (a:R)(m:M R):(M.scale a m).tr=a*m.tr:=by dsimp [M.tr,M.scale];grind
def word : List (R×R)→M R
 | []=>M.eye
 | q::qs=>(ray q.1 q.2).prod (word qs)
def turns (prev first:R):List (R×R)→R
 | []=>first-prev
 | q::qs=>(q.1-prev)*turns q.2 first qs
def reduced (prev first:R):List (R×R)→Prop
 | []=>first≠prev
 | q::qs=>q.1≠prev ∧ reduced q.2 first qs
theorem leading_trace (a b:R)(qs:List (R×R)):
 ((ray a b).prod (word qs)).tr=turns b a qs:=by
 induction qs generalizing a b with
 | nil=>rw [word,M.eyeR];dsimp [turns,ray,M.tr];grind
 | cons q qs ih=>rw [word,←M.assoc,join,line,tr_scale,ih];rfl
theorem nonzero (a b:R)(qs:List (R×R))(h:reduced b a qs):
 ((ray a b).prod (word qs)).tr≠0:=by
 rw [leading_trace]
 induction qs generalizing a b with
 | nil=>change a-b≠0;change a≠b at h;grind
 | cons q qs ih=>
   obtain ⟨hn,hr⟩:=h
   have ht:=ih a q.2 hr
   change (q.1-b)*turns q.2 a qs≠0;grind
/-- (electric edge stiffness, unsigned traversal count); the identity
holds over any field for the all-highest-spin joint block. -/
def top (j:R):List (R×R)→R
 | []=>0
 | q::qs=>q.1*(j*q.2)*(j*q.2+1)+top j qs
def markedLength :List (R×R)→R
 | []=>0
 | q::qs=>q.1*q.2+markedLength qs
def squaredCount :List (R×R)→R
 | []=>0
 | q::qs=>q.1*q.2^2+squaredCount qs
theorem all_spin (j:R)(qs:List (R×R)):
 top j qs=j^2*squaredCount qs+j*markedLength qs:=by
 induction qs with
 | nil=>dsimp [top,squaredCount,markedLength];grind
 | cons q qs ih=>rw [top,squaredCount,markedLength,ih];grind
theorem read_length (two:(2:R)≠0)(qs:List (R×R)):4*top (1/2:R) qs-top 1 qs=markedLength qs:=by
 rw [all_spin,all_spin];grind
theorem read_quadratic (two:(2:R)≠0)(qs:List (R×R)):2*(top 1 qs-2*top (1/2:R) qs)=squaredCount qs:=by
 rw [all_spin,all_spin];grind
#print axioms actual_sl
#print axioms actual_inverse
#print axioms leading_trace
#print axioms nonzero
#print axioms read_length
end LQG.Kinematics.WilsonElectricLength
