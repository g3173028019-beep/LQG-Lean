import LQG.Geometry.FluxMatchingMarginal
import LQG.Geometry.PacketRelabeling
/-! Arbitrary labeled cut of the constituent fluxes. The area-Casimir
numerator is computed from the actual Pauli identity J_i²=3/4 and the
quantum dot on every distinct pair. Internal *positive matching edge
weights* then determine this generally non-scalar matrix expectation. -/
namespace LQG.Geometry.SubsetFluxCasimir
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.FluxMatchingMarginal LQG.Geometry.PacketRelabeling
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast
abbrev Polar (R:Type) := Spinor R×Spinor R
abbrev Marked (R:Type) := Polar R×Polar R×List (Polar R)

def sites (s:List (Polar R)) := s.map (fun p=>tensor p.1 p.2)
def raw (n:Nat) (s:List (Polar R)) := magneticElement n [] (sites s)
def bondW (p q:Polar R) := bracket p.1 q.1*bracket p.2 q.2
def edgeW (n:Nat) (j:Marked R) (s:List (Polar R)) :=
  bondW j.1 j.2.1*raw n (j.2.2++s)
def swapped (n:Nat) (j:Marked R) (s:List (Polar R)) :=
  two n (sites (j.2.2++s)) j.1.1 j.2.1.1 j.2.1.2 j.1.2

theorem edge_readout (n:Nat) (s t:List (Polar R)) (j:Marked R) (hj:j∈pairs s) :
    2*swapped (n+1) j t-raw (n+1) (s++t)=raw (n+1) (s++t)-2*((n+2:Int):R)*edgeW n j t := by
  have h:=unnormalized n (sites (j.2.2++t)) j.1.1 j.2.1.1 j.1.2 j.2.1.2
  have hp:((s++t).map (fun p=>tensor p.1 p.2)).Perm
      ((j.1::j.2.1::(j.2.2++t)).map (fun p=>tensor p.1 p.2)) :=
    ((pairs_perm s j hj).append_right t).map _
  have hu:=perm_sites (n:=n+1) [] hp
  change raw (n+1) (s++t)=two (n+1) (sites (j.2.2++t)) j.1.1 j.2.1.1 j.1.2 j.2.1.2 at hu
  unfold swapped edgeW bondW raw;unfold raw at hu;grind

/-- 4 times the unnormalized reading of (sum_{i in s} J_i)^2. Each
element of pairs s represents a distinct pair of slots, even when labels
coincide. t is kept in the quantum state and is not traced out by hand. -/
def cutFour (n:Nat) (s t:List (Polar R)) :=
  3*(s.length:R)*raw n (s++t)+2*((pairs s).map
    (fun j=>2*swapped n j t-raw n (s++t))).sum

theorem sum_affine {A:Type} (s:List A) (a c:R) (f:A→R) :
    (s.map (fun z=>a-c*f z)).sum=(s.length:R)*a-c*(s.map f).sum := by
  induction s with
  | nil => simp;grind
  | cons h t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ,ih];grind

/-- For 2N slots, normalized flux expectation on m selected slots is
m(m+2)/4 -(N+1) times the expected number of internal matching edges.
Multiplying by the usual fixed area scale gives the area-squared reading
when this partial flux is the surface grasp. It is not a formula for
the mean of the square root itself. -/
theorem arbitrary_cut (n:Nat) (s t:List (Polar R)) :
    cutFour (n+1) s t=(s.length:R)*(s.length+2:R)*raw (n+1) (s++t)-
      4*((n+2:Int):R)*((pairs s).map (fun j=>edgeW n j t)).sum := by
  have he:(pairs s).map (fun j=>2*swapped (n+1) j t-raw (n+1) (s++t))=
      (pairs s).map (fun j=>raw (n+1) (s++t)-2*((n+2:Int):R)*edgeW n j t) := by
    apply List.map_congr_left;exact fun j hj=>edge_readout n s t j hj
  have hN:=congrArg (fun (k:Nat)=>(k:R)) (twice_pairs s)
  simp only [Semiring.natCast_add,Semiring.natCast_mul] at hN
  unfold cutFour;rw [he,sum_affine];grind

#print axioms edge_readout
#print axioms arbitrary_cut
end LQG.Geometry.SubsetFluxCasimir
