import LQG.Canonical.ChangingSpinTrialBounds
import LQG.Canonical.ChangingSpinAllWordGreen
/-! Transplant the high-spin test packet into the original bare j=1/2
Hamiltonian using a real all-creation history prefix: its exterior
coefficients are zero but couplings have not been deleted from H. The
quadratic form, unlike an eigen-equation, is invariant under this
zero extension. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConePencil AllWordGreen
variable {S R:Type}[Field R]
def zerosW (next:S→Bool→S)(v:S→R)(n:Nat)(s:S):weighted next v n s (fun _=>0)=0:=by
  induction n generalizing s with | zero=>simp only [weighted];grind | succ n ih=>simp only [weighted,ih];grind
def zerosH (next:S→Bool→S)(a:S→Bool→R)(n:Nat)(s:S):hopping next a n s (fun _=>0)=0:=by
  induction n generalizing s with | zero=>rfl | succ n ih=>simp only [hopping,ih];grind

def place (k:Nat)(f:V n→R):V (n+k)→R:=match k with
  | 0=>f
  | k+1=>put true (place k f)
def reached (next:S→Bool→S):(k:Nat)→S→S
  | 0,s=>s
  | k+1,s=>reached next k (next s true)
theorem place_weight (next:S→Bool→S)(v:S→R)(n k:Nat)(s:S)(f:V n→R):
    weighted next v (n+k) s (place k f)=weighted next v n (reached next k s) f:=by
  induction k generalizing s with
  | zero=>rfl
  | succ k ih=>
    simp only [place,Nat.add_succ,weighted,put,Bool.false_eq_true,ite_false,ite_true,reached,zerosW,ih];grind
theorem place_hop (next:S→Bool→S)(a:S→Bool→R)(n k:Nat)(s:S)(f:V n→R):
    hopping next a (n+k) s (place k f)=hopping next a n (reached next k s) f:=by
  induction k generalizing s with
  | zero=>rfl
  | succ k ih=>
    simp only [place,Nat.add_succ,hopping,put,Bool.false_eq_true,ite_false,ite_true,reached,zerosH,ih];grind

theorem high_path(k t:Nat)(hs:1≤t):reached nextT k t=t+k:=by
  induction k generalizing t with
  | zero=>rfl
  | succ k ih=>
    have e:nextT t true=t+1:=by simp [nextT,ShellRates.next,Nat.max_eq_right (show 2≤t+1 by omega)]
    rw [reached,e,ih _ (by omega)];omega
theorem initial_path(k:Nat)(hk:0<k):reached nextT k 0=k+1:=by
  cases k with
  | zero=>omega
  | succ k=>change reached nextT k 2=_;rw [high_path k 2 (by decide)];omega

variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def implanted {J:ConeHP.RatLift R}(Q:Roots J)(σ:R)(S L:Nat):V (L+(2*S+L))→R:=
  place (2*S+L) (trial Q σ L (2*S+L+1))

theorem real_mass {J:ConeHP.RatLift R}(Q:Roots J)(σ:R)(sg:σ^2=1)(S L:Nat)(hl:0<L):
    mass nextT (L+(2*S+L)) 0 (implanted Q σ S L)=(L:R)+1:=by
  unfold mass implanted;rw [place_weight,initial_path _ (by omega)]
  exact mass_trial Q σ sg L _
theorem real_energy {J:ConeHP.RatLift R}(Q:Roots J)(g σ:R)(S L:Nat)(hl:0<L):
    eng Q g (L+(2*S+L)) 0 (implanted Q σ S L)=eng Q g L (2*S+L+1) (trial Q σ L (2*S+L+1)):=by
  unfold eng energy implanted;rw [place_weight,place_hop,initial_path _ (by omega)]

#print axioms initial_path
#print axioms real_mass
#print axioms real_energy
end LQG.Canonical.SpinForm
