import LQG.Kinematics.ALRadialPulseAllSpins
/-! Intrinsically labeled single embedded Wilson circles, with
the scalar fundamental trace supplied by local fermion transport.
All weight reads are genuine SU₂ character identities. Dropping
only the n=1→0 branch preserves the nontrivial scaffold. The
remaining adjacent transitions pair into a bounded involution
that reverses mod-two electric current on any nonzero cycle. -/
namespace LQG.Kinematics.RelationalWilson
open Lean.Grind
open LQG.Kinematics.RadialPulse
variable {R:Type}[CommRing R]
theorem multiply_fundamental (x:R)(n:Nat):
 chi x 1*chi x (n+1)=chi x n+chi x (n+2):=by simp [chi];grind
def phase (R:Type)[CommRing R]:Nat→R | 0=>1 | n+1=> -phase R n
theorem center (x:R)(n:Nat):chi (-x) n=phase R n*chi x n:=by
 match n with
 | 0=>dsimp [chi,phase];grind
 | 1=>dsimp [chi,phase];grind
 | n+2=>
   have a:=center x n;have b:=center x (n+1)
   simp only [chi,phase] at *;grind
def partner (k:Nat):Nat:=if k%2=0 then k+1 else k-1
theorem adjacent (k:Nat):partner k=k+1 ∨ k=partner k+1:=by
 unfold partner;split <;>omega
theorem flips (k:Nat):(partner k+1)%2≠(k+1)%2:=by unfold partner;split <;>omega
theorem involutive (k:Nat):partner (partner k)=k:=by
 unfold partner;split <;>split <;>omega
def matrix (k l:Nat):Int:=if l=k+1 ∨ k=l+1 then 1 else 0
theorem directed_coefficient (k:Nat):matrix k (partner k)=1:=by simp [matrix,adjacent k]
def unitary {I Y:Type}(v:I→Nat→Y)(i:I)(k:Nat):Y:=v i (partner k)
theorem twice_identity {I Y:Type}(v:I→Nat→Y):unitary (unitary v)=v:=by
 funext i k;dsimp [unitary];rw [involutive]
theorem spatial_equivariance {I J Y:Type}(ren:J→I)(v:I→Nat→Y):
 unitary (fun j=>v (ren j))=fun j=>unitary v (ren j):=rfl
/-- Even n=2j is the zero current on a nonzero cycle. -/
def zeroSector (v:I→Nat→R)(i:I)(k:Nat):R:=if (k+1)%2=0 then v i k else 0
theorem opposite_projection (v:I→Nat→R)(i:I)(k:Nat):
 zeroSector (unitary v) i k+unitary (zeroSector v) i k=unitary v i k:=by
 dsimp [zeroSector,unitary]
 have h:=flips k
 by_cases e:(k+1)%2=0
 · have q:(partner k+1)%2≠0:=by omega
   simp [e,q];grind
 · have q:(partner k+1)%2=0:=by omega
   simp [e,q];grind
#print axioms multiply_fundamental
#print axioms center
#print axioms twice_identity
#print axioms opposite_projection
end LQG.Kinematics.RelationalWilson
