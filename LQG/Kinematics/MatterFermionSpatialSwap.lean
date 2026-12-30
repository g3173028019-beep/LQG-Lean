import LQG.Kinematics.MatterOpenWilsonSinglet

/-! Why swapping both occupied sites has opposite outcomes for identical
fermions and for bosons. The sign is read from the actual antisymmetric
two-particle tensor on the four one-particle modes (two sites × two
spin labels), not from postulating a sign for the spin singlet. At
each site we retain exactly one particle. No dynamical statistics or
other stabilizers are inferred from this finite projection. -/
namespace LQG.Kinematics.Matter
open TwoPetal ClosedCarrier
universe u
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
abbrev Mode := Bool×Bool
def entry (C:M K):Bool→Bool→K
  | false,false=>C.a
  | false,true=>C.b
  | true,false=>C.c
  | true,true=>C.d
/-- The canonical identification of the one-per-site subspace of the
second exterior power (fermionic=true) or symmetric square (false).
All same-site amplitudes are exactly zero in this occupation sector. -/
def amplitude (fermionic:Bool) (C:M K) (a b:Mode):K:=
  match a.1,b.1 with
  | false,true=>entry C a.2 b.2
  | true,false=>if fermionic then -entry C b.2 a.2 else entry C b.2 a.2
  | _,_=>0
theorem alternating (C:M K) (a b:Mode):amplitude true C b a= -amplitude true C a b:=by
  rcases a with ⟨sa,a⟩;rcases b with ⟨sb,b⟩;cases sa <;> cases sb <;> dsimp [amplitude] <;> grind
theorem symmetric (C:M K) (a b:Mode):amplitude false C b a=amplitude false C a b:=by
  rcases a with ⟨sa,a⟩;rcases b with ⟨sb,b⟩;cases sa <;> cases sb <;> rfl
def sample (f:Mode→Mode→K):M K:=
  ⟨f (false,false) (true,false),f (false,false) (true,true),
   f (false,true) (true,false),f (false,true) (true,true)⟩
theorem sample_amp (statistics:Bool) (C:M K):sample (amplitude statistics C)=C:=rfl
def moveSite (a:Mode):Mode:=(!a.1,a.2)
def exchange (statistics:Bool) (F:Wave s) (a:U s):M K:=
  sample (fun x y=>amplitude statistics (F a⁻¹) (moveSite x) (moveSite y))
theorem fock_sign (stat:Bool) (F:Wave s) (a:U s):
    exchange s stat F a=if stat then M.scale (-1) (trans (F a⁻¹)) else trans (F a⁻¹):=by
  cases stat <;> apply M.ext <;> dsimp [exchange,sample,amplitude,moveSite,entry,trans,M.scale] <;> grind
/-- SU(2) inversion of the defining open Wilson spinor and transposing
the two physical indices gives the minus already present in epsilon. -/
theorem geometric_sign (z:K) (a:U s):
    trans (packet s z a⁻¹)=M.scale (-1) (packet s z a):=by
  change trans (M.scale z (a.val.adj.prod eps))=M.scale (-1) (M.scale z (a.val.prod eps))
  apply M.ext <;> dsimp [trans,M.scale,M.prod,eps,M.adj] <;> grind
theorem exchange_fermions {F:Wave s} (H:Gauss s F):exchange s true F=F:=by
  rw [classify s H];funext a;rw [fock_sign,geometric_sign]
  apply M.ext <;> dsimp [M.scale] <;> grind
theorem exchange_bosons {F:Wave s} (H:Gauss s F) (a:U s):
    exchange s false F a=M.scale (-1) (F a):=by rw [classify s H,fock_sign];exact geometric_sign s _ _
theorem boson_even_vanishes {F:Wave s} (H:Gauss s F) (even:exchange s false F=F):
    F=packet s 0:=by
  have a:=congrArg M.b ((congrFun even 1).symm.trans (exchange_bosons s H 1))
  dsimp [M.scale] at a
  have z:read s F=0:=s.twice _ (by dsimp [read];grind)
  exact (classify s H).trans (congrArg (packet s) z)
/-- A proper ambient pi rotation around the z axis, not an abstract
flipping of tensor indices or exchange of spatial orientation. The
marked line runs from (a,0,0) to (b,0,0). -/
def rotateSeg (a b:K) (p:K×K×K):K×K×K:=(a+b-p.1,-p.2.1,p.2.2)
theorem rotate_back (a b:K) (p:K×K×K):rotateSeg a b (rotateSeg a b p)=p:=by
  apply Prod.ext
  · dsimp [rotateSeg];grind
  · apply Prod.ext
    · dsimp [rotateSeg];grind
    · rfl
theorem segment_reversed (a b t:K):
    rotateSeg a b ((1-t)*a+t*b,0,0)=((1-(1-t))*a+(1-t)*b,0,0):=by
  apply Prod.ext
  · dsimp [rotateSeg];grind
  · apply Prod.ext
    · dsimp [rotateSeg];grind
    · rfl
#print axioms alternating
#print axioms exchange_fermions
#print axioms boson_even_vanishes
#print axioms segment_reversed
end LQG.Kinematics.Matter
