import LQG.Canonical.ChangingSpinAllWordGreen
/-! Every ORIGINAL finite graph-word diagonal has a one-dimensional
*affine* update along its ordered history. Full child response =
forward cavity + squared forward transfer times the full parent
response. This is an exact rank-one update, not deletion of the
back edge; valid for the Schur data of either sign. -/
namespace LQG.Canonical.FullTrace
open Lean.Grind Std ConeHP ConePencil AllWordGreen
variable {K S:Type}[CommRing K]
def transfer (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K):(n:Nat)→S→V n→K
  | _,_,.root=>1
  | n+1,s,.child b p=>a s b*G n (next s b)*transfer next a G n (next s b) p

theorem column_transfer (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K)(n:Nat)(s:S)(p:V n):
    fieldColumn next a G n s p=G n s*transfer next a G n s p:=by
  induction p generalizing s with
  | root=>simp only [fieldColumn,transfer,Semiring.mul_one]
  | child b p ih=>simp only [fieldColumn,transfer,ih];grind
theorem row_transfer (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K)(n:Nat)(s:S)(p:V n):
    entry next a G n s p .root=G n s*transfer next a G n s p:=by
  induction p generalizing s with
  | root=>simp only [entry,fieldColumn,transfer,Semiring.mul_one]
  | child b p ih=>simp only [entry,fieldColumn,put,transfer,ih];grind

def update (a M P:K):K:=M+a^2*M^2*P
def follow (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K):(n:Nat)→S→K→V n→K
  | _,_,P,.root=>P
  | n+1,s,P,.child b p=>follow next a G n (next s b) (update (a s b) (G n (next s b)) P) p

theorem shifted_trace (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K)(n:Nat)(s:S)(P:K)(p:V n):
    follow next a G n s P p=
      entry next a G n s p p+(transfer next a G n s p)^2*(P-G n s):=by
  induction p generalizing s P with
  | root=>simp only [follow,entry,fieldColumn,transfer];grind
  | @child n b p ih=>
    rw [follow,ih]
    simp only [entry,put,ite_true,transfer,fieldColumn,row_transfer,column_transfer,update]
    grind
theorem diagonal (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K)(n:Nat)(s:S)(p:V n):
    entry next a G n s p p=follow next a G n s (G n s) p:=by rw [shifted_trace];grind
#print axioms shifted_trace
#print axioms diagonal
end LQG.Canonical.FullTrace
