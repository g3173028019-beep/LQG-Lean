import LQG.Geometry.VolumeEigenChannel
/-! The intermediate-spin probabilities of an individual volume eigenstate,
including every interior channel, from its characteristic polynomial.
Works over any ordered scalar field; no simplicity or eigenstate norm
comes from a choice of numerical eigensolver. -/
namespace LQG.Geometry.VolumeEigenWeights
open Lean.Grind Std LQG.Geometry.VolumeEigenChannel LQG.Geometry.VolumeSpectralPolynomials
set_option maxHeartbeats 1550000
variable {R:Type} [Field R]

def metric (u v:Nat→R) (k:Nat) := prodE v k/prodE u k
def weight (u v:Nat→R) (x:R) (k:Nat) := metric u v k*(wave u v x k)^2
def total (u v:Nat→R) (x:R) : Nat→R
 | 0=>weight u v x 0 | k+1=>total u v x k+weight u v x (k+1)
def bondProd (u v:Nat→R) (k:Nat) := prodE u k*prodE v k

theorem coordinate (u v:Nat→R) (x:R) (k:Nat)
 (hu:∀i,i<k→u i≠0) (hv:∀i,i<k→v i≠0) :
 bondProd u v k*weight u v x k=(poly (bond u v) x k)^2 := by
 have a:=Field.mul_inv_cancel (nzprefix u k hu);have b:=Field.mul_inv_cancel (nzprefix v k hv)
 let t:=poly (bond u v) x k
 have g:prodE u k*metric u v k=prodE v k := by unfold metric;rw [Field.div_eq_mul_inv];grind
 have f:prodE v k*wave u v x k=t:=by unfold wave;rw [Field.div_eq_mul_inv];dsimp [t];grind
 unfold bondProd weight
 calc _ = (prodE u k*metric u v k)*(prodE v k)*(wave u v x k)^2 := by grind
      _ = (prodE v k*wave u v x k)^2 := by rw [g];grind
      _ = _ := by rw [f]

theorem norm_identity (u v:Nat→R) (x:R) (m:Nat)
 (hu:∀k,k<m→u k≠0) (hv:∀k,k<m→v k≠0) :
 bondProd u v m*total u v x m=mass (bond u v) x m := by
 induction m with
 | zero=>simp only [total,mass];rw [coordinate _ _ _ _ hu hv];simp [poly] <;> grind
 | succ m ih=>
   have a:=ih (fun k hk=>hu k (by omega)) (fun k hk=>hv k (by omega))
   have step:bondProd u v (m+1)=(u m*v m)*bondProd u v m := by simp only [bondProd,prodE];grind
   change bondProd u v (m+1)*(total u v x m+weight u v x (m+1))=_
   calc _ = (u m*v m)*(bondProd u v m*total u v x m)+bondProd u v (m+1)*weight u v x (m+1) := by rw [step];grind
        _ = _ := by rw [a,coordinate _ _ _ _ hu hv];simp only [mass,bond];grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem sqpos (x:R) : 0≤x^2 := by
 by_cases h:0≤x
 · have z:=OrderedRing.mul_nonneg h h;grind
 · have p:0≤ -x:=by grind
   have z:=OrderedRing.mul_nonneg p p;grind
theorem norm_pos (L:Nat→R) (x:R) (m:Nat) (h:∀k,k<m→0<L (k+1)) : 0<mass L x m := by
 induction m with
 | zero=>exact OrderedRing.zero_lt_one
 | succ m ih=>
   have z:=OrderedRing.mul_pos (h m (by omega)) (ih (fun k hk=>h k (by omega)));have s:=sqpos (poly L x (m+1))
   simp only [mass];grind
theorem simple (L:Nat→R) (x:R) (m:Nat) (h:∀k,k<m→0<L (k+1)) (root:poly L x (m+1)=0) :
 0<slope L x (m+1)*poly L x m ∧ slope L x (m+1)≠0 ∧ poly L x m≠0 := by
 have a:=CD_diagonal L x m;rw [root] at a;have b:=norm_pos L x m h
 exact ⟨by grind,by intro z;rw [z] at a;grind,by intro z;rw [z] at a;grind⟩

/-- Normalization for every real algebraic eigenvalue, not just a
rational spectral root. The left endpoint intensity is the reciprocal
of total, because the recurrence fixes wave(0)=1 and metric(0)=1. -/
theorem intensity (u v:Nat→R) (x:R) (m:Nat)
 (hu:∀k,k<m→0<u k) (hv:∀k,k<m→0<v k) (root:poly (bond u v) x (m+1)=0) :
 bondProd u v m*total u v x m=slope (bond u v) x (m+1)*poly (bond u v) x m ∧
 0<slope (bond u v) x (m+1)*poly (bond u v) x m := by
 have a:=norm_identity u v x m (fun k hk=>by have t:=hu k hk;grind) (fun k hk=>by have t:=hv k hk;grind)
 have b:=CD_diagonal (bond u v) x m;rw [root] at b
 exact ⟨by grind,(simple (R:=R) (bond u v) x m (fun k hk=>OrderedRing.mul_pos (hu k hk) (hv k hk)) root).1⟩
#print axioms coordinate
#print axioms intensity
end LQG.Geometry.VolumeEigenWeights
