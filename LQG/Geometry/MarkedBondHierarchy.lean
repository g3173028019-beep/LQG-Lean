import LQG.Geometry.CutFluxVariance
/-! All higher *disjoint* marked pair-singlet readings, at unrestricted
finite valence. Start with actual magnetic packet amplitudes with every
marked ket pair antisymmetrized. Only after that operation is the complete
marked-deletion formula used. -/
namespace LQG.Geometry.MarkedBondHierarchy
open Lean.Grind
open LQG.Geometry.GeneralSpinorGaussNorm LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.FluxMatchingMarginal
open LQG.Geometry.AllHalfProjectorCoefficients
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast
abbrev Mark (R:Type) := Polar R×Polar R

def rawAntis (k:Nat) : List (Mark R)→List (Site R)→R
  | [],ds => magneticElement k [] ds
  | (p,q)::M,ds =>
    rawAntis k M (tensor p.1 p.2::tensor q.1 q.2::ds)-
    rawAntis k M (tensor p.1 q.2::tensor q.1 p.2::ds)
def bondProduct : List (Mark R)→R
  | [] => 1
  | (p,q)::M => bondW p q*bondProduct M
def rise : Nat→Nat→Int
  | _,0 => 1
  | n,k+1 => rise (n+1) k*(n+2:Int)

theorem rise_factorial (n k:Nat) : rise n k*fac (n+1)=fac (n+k+1) := by
  induction k generalizing n with
  | zero => simp [rise]
  | succ k ih =>
    have h:=ih (n+1)
    have hn:n+1+k+1=n+(k+1)+1 := by omega
    rw [hn] at h
    change rise (n+1) k*((n+2:Int))*fac (n+1)=_
    rw [fac] at h
    grind

/-- For 2N total half-spins, r supplied disjoint marked pairs with n=N−r
unmarked pairs, divide by 2^r for the orthogonal singlet projections.
The hierarchic coefficient rise(n,r)=(N+1)!/(N+1-r)! is exact. -/
theorem arbitrary_disjoint (n:Nat) (M:List (Mark R)) (ds:List (Site R)) :
    rawAntis (n+M.length) M ds=(rise n M.length:R)*bondProduct M*magneticElement n [] ds := by
  induction M generalizing n ds with
  | nil => simp [rawAntis,rise,bondProduct];grind
  | cons m M ih =>
    rcases m with ⟨u,v⟩
    have he:n+(M.length+1)=n+1+M.length := by omega
    simp only [List.length_cons,he,rawAntis,ih,bondProduct,rise]
    have h:=unnormalized n ds u.1 v.1 u.2 v.2
    unfold two at h;unfold bondW;grind

#print axioms rise_factorial
#print axioms arbitrary_disjoint
end LQG.Geometry.MarkedBondHierarchy
