import LQG.Kinematics.FourContactDiffeomorphism
/-! No independent orientation flips of the two carrier loops in the
four-contact network. Given the integer lifts induced on marked
quarter-turns by monotone degree ±1 circle maps, every four-step
period contains exactly four strictly monotone integer steps, so every
step has size one. The second carrier encounters the same sites in the
reverse order. The common permutation forces equal winding signs;
the image on vertices has at most eight elements, not 4! or two
independent dihedral groups. Supplying those ordinary degree-one circle
lifts, not a claim about arbitrary discontinuous point bijections, is
the hypothesis of the upper bound. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.DeckStabilizer
inductive Sense | positive | negative deriving DecidableEq
def act (s:Sense) (x:Int):Int:=match s with | .positive=>x | .negative=>-x
def encode:Mark→Int | .E=>0 | .N=>1 | .W=>2 | .S=>3
def decode (x:Int):Mark:=if x%4=0 then .E else if x%4=1 then .N else if x%4=2 then .W else .S
theorem encode_decode (x:Int):encode (decode x)=x%4:=by
  by_cases a:x%4=0
  · simp [decode,a,encode]
  by_cases b:x%4=1
  · simp [decode,a,b,encode]
  by_cases c:x%4=2
  · simp [decode,a,b,c,encode]
  have d:x%4=3:=by omega
  simp [decode,d,encode]
theorem decode_encode (j:Mark):decode (encode j)=j:=by cases j <;> decide
theorem same_phase {a b:Int}:decode a=decode b ↔ a%4=b%4:=by
  constructor
  · intro h;exact (encode_decode a).symm.trans ((congrArg encode h).trans (encode_decode b))
  · intro e;simp only [decode,e]

structure Teeth (s:Sense) where
  atTurn:Int→Int
  ordered:∀n,act s (atTurn n)<act s (atTurn (n+1))
  period:∀n,act s (atTurn (n+4))=act s (atTurn n)+4
theorem unit_step {s:Sense} (F:Teeth s) (n:Int):act s (F.atTurn (n+1))=act s (F.atTurn n)+1:=by
  have a:=F.ordered n;have b:=F.ordered (n+1);have c:=F.ordered (n+2);have d:=F.ordered (n+3)
  have e:=F.period n
  rw [show n+1+1=n+2 by omega] at b
  rw [show n+2+1=n+3 by omega] at c;rw [show n+3+1=n+4 by omega] at d
  omega
theorem affine {s:Sense} (F:Teeth s) (n:Int):F.atTurn n=F.atTurn 0+act s n:=by
  let good (x:Int):Prop:=F.atTurn x=F.atTurn 0+act s x
  have base:good 0:=by unfold good;cases s <;> simp [act]
  have next (z:Int) (hz:good z):good (z+1):=by 
    have e:=unit_step F z;unfold good at *;cases s <;> dsimp [act] at * <;> omega
  have prev (z:Int) (hz:good (z+1)):good z:=by
    have e:=unit_step F z;unfold good at *;cases s <;> dsimp [act] at * <;> omega
  change good n
  cases n with
  | ofNat m=>
    induction m with
    | zero=>exact base
    | succ m ih=>exact next (.ofNat m) ih
  | negSucc m=>
    induction m with
    | zero=>exact prev (-1) (by simpa using base)
    | succ m ih=>apply prev;simpa only [show (Int.negSucc (m+1))+1=.negSucc m by omega] using ih

/-- Each n labels position n on the first and −n on the second loop.
Applying their lift maps must land back at one and the same physical
site. In particular the common spatial permutation detects orientation. -/
def joint {s t:Sense} (F:Teeth s) (G:Teeth t):Prop:=
  ∀n,decode (F.atTurn n)=decode (-(G.atTurn (-n)))
theorem signs_lock {s t:Sense} (F:Teeth s) (G:Teeth t) (agree:joint F G):s=t:=by
  have base:=same_phase.mp (agree 0);have one:=same_phase.mp (agree 1)
  rw [affine F 1,affine G (-1)] at one
  cases s <;> cases t <;> dsimp [act] at * <;> first | rfl | omega
def image (s:Sense) (start m:Mark):Mark:=decode (encode start+act s (encode m))
theorem induced {s t:Sense} (F:Teeth s) (G:Teeth t) (agree:joint F G):
    s=t ∧ ∀m,decode (F.atTurn (encode m))=image s (decode (F.atTurn 0)) m:=by
  refine ⟨signs_lock F G agree,fun m=>?_⟩
  unfold image;rw [encode_decode,affine F];apply same_phase.mpr;omega
#print axioms unit_step
#print axioms signs_lock
#print axioms induced
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.DeckStabilizer
