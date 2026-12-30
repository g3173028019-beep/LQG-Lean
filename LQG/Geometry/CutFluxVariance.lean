import LQG.Geometry.CutPairRows
/-! Full second moment of the partial flux square in finite-valence projected
coherent states. An ordered pair of distinct internal edges contributes to
the factorial moment precisely when it is disjoint. The actual overlapping
Pauli products have already been accounted for; simply dropping overlapping
operators would give a wrong coefficient in the final variance. -/
namespace LQG.Geometry.CutFluxVariance
open Lean.Grind
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.PacketRelabeling
open LQG.Geometry.CutBondCrossings LQG.Geometry.CutPairRows
open LQG.Geometry.CoherentMatchingMultilinear LQG.Geometry.TwoRayCoherentIntertwiner
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def antisSum (n:Nat) (s t:List (Polar R)) :=
  ((pairs s).map (fun j=>antis n j.1 j.2.1 (j.2.2++t))).sum
def doubleRows (n:Nat) (s t:List (Polar R)) :=
  ((pairs s).map (fun j=>sumRow2 n j.1 j.2.1 j.2.2 t)).sum
def inside2 (n:Nat) (s t:List (Polar R)) :=
  ((pairs s).map (fun j=>pairMass2 n j.1 j.2.1 j.2.2 t)).sum

theorem antis_sum (n:Nat) (s t:List (Polar R)) :
    antisSum (n+1) s t=((n+2:Int):R)*inside n s t := by
  unfold antisSum inside edgeW
  simp only [antis_one]
  rw [←sum_out_factor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _;grind

theorem rows_sum (n:Nat) (s t:List (Polar R)) :
    doubleRows (n+2) s t=2*(s.length:R)*antisSum (n+2) s t+
      2*((n+3:Int):R)*((n+2:Int):R)*inside2 n s t := by
  have hm:(pairs s).map (fun j=>sumRow2 (n+2) j.1 j.2.1 j.2.2 t)=
    (pairs s).map (fun j=>2*(s.length:R)*antis (n+2) j.1 j.2.1 (j.2.2++t)+
    2*((n+3:Int):R)*((n+2:Int):R)*pairMass2 n j.1 j.2.1 j.2.2 t) := by
    apply List.map_congr_left
    intro j hj
    have hlen:=(pairs_perm s j hj).length_eq
    simp only [List.length_cons] at hlen
    have hl:(s.length:R)=(j.2.2.length:R)+2 := by
      have h:=congrArg (fun (q:Nat)=>(q:R)) hlen
      simp only [Semiring.natCast_succ] at h;grind
    rw [row_exact,hl]
  unfold doubleRows antisSum inside2
  rw [hm,sum_pieces,sum_out_factor,sum_out_factor]

/-- Actual quadratic expansion of (4 J_S²)^2. The coefficient 8 multiplies
the symmetric ordered rows of L², L=sum_{edges e in S}(I−swap_e).
Indeed 4 J_S²=m(m+2)I−4L by the physical local Pauli identity. -/
def cutSixteenFourth (n:Nat) (s t:List (Polar R)) :=
  let M:=(s.length:R)*((s.length:R)+2)
  M^2*raw n (s++t)-8*M*antisSum n s t+8*doubleRows n s t

/-- H=raw norm numerator; I and I2 are total raw weights of marked
internal edges and ordered disjoint pairs, respectively. At 2N slots,
H>0 and with X the number of internal bonds in a randomly sampled
determinant-weighted matching, this says exactly:
Var(J_S²) = m(N+1) E[X] + N(N+1) E[X(X−1)] − (N+1)² E[X]².
All denominators are cleared below. -/
theorem full_variance (n:Nat) (s t:List (Polar R)) :
    raw (n+2) (s++t)*cutSixteenFourth (n+2) s t-(cutFour (n+2) s t)^2=
    16*(raw (n+2) (s++t)*((s.length:R)*((n+3:Int):R)*inside (n+1) s t+
         ((n+2:Int):R)*((n+3:Int):R)*inside2 n s t)-
         (((n+3:Int):R)*inside (n+1) s t)^2) := by
  have h:=arbitrary_cut (n+1) s t
  rw [h,cutSixteenFourth,rows_sum,antis_sum]
  unfold inside
  grind

#print axioms rows_sum
#print axioms full_variance
end LQG.Geometry.CutFluxVariance
