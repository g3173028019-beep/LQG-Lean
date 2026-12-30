import LQG.Canonical.ChangingSpinCutComm
namespace LQG.Canonical.SpinTail
open Lean.Grind Std ConePencil SpinForm
/-- Chronological indexing, the reverse of the project's newest-first physical words. -/
def chron : V n→List Bool
 | .root=>[]
 | .child b p=>b::chron p
def readWord : (n:Nat)→List Bool→Option (V n)
 | _,[]=>some .root
 | 0,_::_=>none
 | n+1,b::u=>(readWord n u).map (fun p=>.child b p)
theorem chron_word(n:Nat)(p:V n):chron p=(word p).reverse:=by
 induction p with
 | root=>rfl
 | child b p ih=>simp [chron,word,List.reverse_append,ih]
theorem distinct(n:Nat)(p:V n):readWord n (chron p)=some p:=by
 induction p with
 | root=>simp [readWord,chron]
 | child b p ih=>simp [chron,readWord,ih]
theorem all_words(n:Nat)(u:List Bool)(h:u.length≤n):∃p:V n,chron p=u:=by
 induction n generalizing u with
 | zero=>cases u with
          | nil=>exact ⟨.root,rfl⟩
          | cons b u=>simp at h
 | succ n ih=>cases u with
              | nil=>exact ⟨.root,rfl⟩
              | cons b u=>
                have k:u.length≤n:=by simpa using h
                obtain ⟨p,hp⟩:=ih u k
                exact ⟨.child b p,by simp [chron,hp]⟩
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
/-- If each word detector has at most K integrated return probability,
the rank of the physical depth d ball is exactly 2^(d+1)-1. -/
theorem word_ball_time(d:Nat)(T K:R)(P:V d→R)(per:∀p,T*P p≤K):
 T*pointSum d P≤((2:R)^(d+1)-1)*K:=by
 induction d with
 | zero=>have e:=per .root
         simp only [pointSum,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul];grind
 | succ d ih=>
   have r:=per .root
   have x:=ih (fun p=>P (.child true p)) (fun p=>per (.child true p))
   have y:=ih (fun p=>P (.child false p)) (fun p=>per (.child false p))
   change T*(P .root+pointSum d (fun p=>P (.child true p))+pointSum d (fun p=>P (.child false p)))≤((2:R)^((d+1)+1)-1)*K
   rw [Semiring.pow_succ (2:R) (d+1)];grind
def partialSum (f:Nat→R):Nat→R
 | 0=>0
 | n+1=>partialSum f n+f n
/-- Tail-sum identity applied to measured occupation of the balls.
E min(depth,k)=k−sum_{d<k}P(depth≤d), yielding the logarithmic lower bound. -/
theorem depth_shortfall(T K:R)(inBall:Nat→R)(per:∀d,T*inBall d≤((2:R)^(d+1)-1)*K)(k:Nat):
 T*partialSum inBall k≤((2:R)^(k+1)-2-(k:R))*K:=by
 induction k with
 | zero=>simp only [partialSum,Semiring.pow_succ,Semiring.pow_zero,Semiring.natCast_zero,Semiring.one_mul];grind
 | succ k ih=>have h:=per k
              simp only [partialSum,Semiring.natCast_succ]
              rw [Semiring.pow_succ (2:R) (k+1)];grind
#print axioms word_ball_time
#print axioms depth_shortfall
end LQG.Canonical.SpinTail
