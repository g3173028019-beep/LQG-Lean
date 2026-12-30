import LQG.Canonical.ChangingSpinFormPhysical
/-! Forward weighted packets on a *thick binary subtree*, not on a
single all-raising ray. Each phase-adjusted outgoing layer has unit
mass even though its spin distribution broadens. This recovers the
factor 2 at the lower/upper variational edge rather than the smaller
single-ray threshold. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConePencil
variable {S R:Type}[Field R]
attribute [local instance] Semiring.natCast
def packet (next:S→Bool→S)(r:S→Bool→R)(phase:R):(n:Nat)→S→V n→R
  | _,_,.root=>1
  | n+1,s,.child b p=>phase*r s b*packet next r phase n (next s b) p
def nodeSum (next:S→Bool→S)(r:S→Bool→R)(v:S→R):(n:Nat)→S→R
  | 0,s=>v s
  | n+1,s=>v s+(r s true)^2*nodeSum next r v n (next s true)+(r s false)^2*nodeSum next r v n (next s false)
def lowerLayers (next:S→Bool→S)(r:S→Bool→R)(v:S→R):(n:Nat)→S→R
  | 0,_=>0
  | n+1,s=>nodeSum next r v n s

theorem w_scale(next:S→Bool→S)(v:S→R)(n:Nat)(s:S)(k:R)(u:V n→R):
    weighted next v n s (fun q=>k*u q)=k^2*weighted next v n s u:=by
  induction n generalizing s with
  | zero=>simp only [weighted];grind
  | succ n ih=>simp only [weighted,ih];grind
theorem h_scale(next:S→Bool→S)(a:S→Bool→R)(n:Nat)(s:S)(k:R)(u:V n→R):
    hopping next a n s (fun q=>k*u q)=k^2*hopping next a n s u:=by
  induction n generalizing s with
  | zero=>simp only [hopping];grind
  | succ n ih=>simp only [hopping,ih];grind

theorem diagonal_packet(next:S→Bool→S)(r:S→Bool→R)(v:S→R)(σ:R)(phase:σ^2=1)(n:Nat)(s:S):
    weighted next v n s (packet next r σ n s)=nodeSum next r v n s:=by
  induction n generalizing s with
  | zero=>simp only [weighted,packet,nodeSum];grind
  | succ n ih=>
    simp only [weighted,packet,w_scale,ih,nodeSum]
    have up:=congrArg (fun t:R=>t*(r s true)^2*nodeSum next r v n (next s true)) phase
    have dn:=congrArg (fun t:R=>t*(r s false)^2*nodeSum next r v n (next s false)) phase;grind

theorem off_packet(next:S→Bool→S)(r a:S→Bool→R)(A:S→R)
    (matchRow:∀s,a s true*r s true+a s false*r s false=A s)
    (σ:R)(phase:σ^2=1)(n:Nat)(s:S):
    hopping next a n s (packet next r σ n s)=2*σ*lowerLayers next r A n s:=by
  induction n generalizing s with
  | zero=>simp only [hopping,lowerLayers];grind
  | succ n ih=>
    have idn:lowerLayers next r A (n+1) s=A s+(r s true)^2*lowerLayers next r A n (next s true)+
      (r s false)^2*lowerLayers next r A n (next s false):=by cases n <;>simp only [lowerLayers,nodeSum] <;>grind
    simp only [hopping,packet,h_scale,ih,idn]
    have third:=congrArg (fun t:R=>σ*t) phase
    have up:=congrArg (fun t:R=>t*(r s true)^2*lowerLayers next r A n (next s true)) third
    have dn:=congrArg (fun t:R=>t*(r s false)^2*lowerLayers next r A n (next s false)) third
    rw [←matchRow];grind

theorem packet_mass(next:S→Bool→S)(r:S→Bool→R)(unitRow:∀s,(r s true)^2+(r s false)^2=1)
    (σ:R)(phase:σ^2=1)(n:Nat)(s:S):
    mass next n s (packet next r σ n s)=(n: R)+1:=by
  rw [mass,diagonal_packet _ _ _ _ phase]
  induction n generalizing s with
  | zero=>simp only [nodeSum,Semiring.natCast_zero];grind
  | succ n ih=>
    simp only [nodeSum,ih]
    have e:=congrArg (fun t:R=>t*((n:R)+1)) (unitRow s)
    have nn:((n+1:Nat):R)=(n:R)+1:=Semiring.natCast_succ n
    grind

/-- Real amplitudes normalized by the exact outgoing hopping norm. -/
def direction (a:S→Bool→R)(A:S→R)(s:S)(b:Bool):R:=a s b*(A s)⁻¹
theorem directions (a:S→Bool→R)(A:S→R)(nonzero:∀s,A s≠0)
    (squares:∀s,(A s)^2=(a s true)^2+(a s false)^2)(s:S):
    (direction a A s true)^2+(direction a A s false)^2=1 ∧
    a s true*direction a A s true+a s false*direction a A s false=A s:=by
  let r:=(A s)⁻¹
  have one:A s*r=1:=Field.mul_inv_cancel (nonzero s)
  have so:=squares s
  have d:=congrArg (fun t:R=>t*r*r) so
  have e:=congrArg (fun t:R=>t*t) one
  have f:=congrArg (fun t:R=>t*A s) one
  have g:=congrArg (fun t:R=>t*r) so
  change (a s true*r)^2+(a s false*r)^2=1 ∧ a s true*(a s true*r)+a s false*(a s false*r)=A s
  constructor <;>grind

#print axioms diagonal_packet
#print axioms off_packet
#print axioms packet_mass
end LQG.Canonical.SpinForm
