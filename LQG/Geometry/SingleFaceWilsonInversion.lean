import LQG.Geometry.HusimiAngularInterpolation
namespace LQG.Geometry.SingleFaceWilsonInversion
open Lean.Grind LQG.Geometry.HusimiAngularInterpolation
open LQG.Geometry.VolumeEigenChannel (cancelF)
variable {R:Type} [Field R]

/-- Nonzero angular rank normalization cancels before inversion. The
physical nodes are 1-l(l+1)/j and the positive normalization A_(j,l)^L. -/
theorem kernel_extract (nodes:List R) (coef:List R) (a:R→R) (L:Nat)
  (nd:nodes.Nodup) (len:coef.length<=nodes.length) (nz:∀x∈nodes,a x≠0)
  (van:∀x∈nodes,(a x)^L * H coef x=0):∀z∈coef,z=0 := by
 apply roots nodes coef nd len
 intro x hx
 apply cancelF _ _ ((a x)^L) (nonzero_pow _ (nz x hx) _)
 rw [van x hx];grind

/-- Arbitrary coherences outside the occupation number sectors need not be
retained for the scalar transfer: on every joint outcome the amplitude is
the common scalar raised to its population. -/
def occupations : List Bool→Nat
 | []=>0
 | true::t=>occupations t+1
 | false::t=>occupations t
def product (r:R):List Bool→R
 | []=>1
 | true::t=>r*product r t
 | false::t=>product r t
theorem by_count (r:R) (bs:List Bool):product r bs=r^(occupations bs) := by
 induction bs with
 | nil=>simp [product,occupations,Semiring.pow_zero]
 | cons b t ih=>
   cases b <;> simp only [product,occupations,ih,Semiring.pow_succ] <;> grind

def casEdge (a:Nat):Nat:=a*(a+1)
theorem rankStep (k:Nat):casEdge (k+1)=casEdge k + (2*k+2) := by
 simp only [casEdge];grind
theorem strict_rank (a d:Nat):casEdge a<casEdge (a+d+1) := by
 induction d with
 | zero=>rw [Nat.add_zero,rankStep];omega
 | succ d ih=>
   rw [show a+(d+1)+1=(a+d+1)+1 by omega,rankStep]
   omega
#print axioms kernel_extract
#print axioms by_count
#print axioms strict_rank
end LQG.Geometry.SingleFaceWilsonInversion
