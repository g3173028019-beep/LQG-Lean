import LQG.Geometry.SubsetFluxCasimir
/-! Gauss-projected area Casimir versus *crossing*, rather than internal,
valence bonds. The constant subtraction is essential; simply counting a
unit of area per edge crossing is not the area operator. -/
namespace LQG.Geometry.CutBondCrossings
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.CoherentMatchingMultilinear LQG.Geometry.PacketRelabeling LQG.Geometry.SubsetFluxCasimir
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

theorem raw_haf (n:Nat) (v:List (Polar R)) : raw n v=haf bondW n v :=
  arbitrary_spinor_element n v
theorem raw_move (n:Nat) (p:Polar R) (s t:List (Polar R)) :
    raw n (s++p::t)=raw n (p::(s++t)) :=
  perm_sites n [] (List.perm_middle.map _)
theorem bond_symm (p q:Polar R) : bondW p q=bondW q p := by unfold bondW bracket;grind

def near (n:Nat) (p:Polar R) (s t:List (Polar R)) :=
  ((holesG s).map (fun j=>bondW p j.1*raw n (j.2++t))).sum
def far (n:Nat) (p:Polar R) (s t:List (Polar R)) :=
  ((holesG t).map (fun j=>bondW p j.1*raw n (s++j.2))).sum
def inside (n:Nat) (s t:List (Polar R)) :=
  ((pairs s).map (fun j=>edgeW n j t)).sum
def crossW (n:Nat) (s t:List (Polar R)) :=
  ((holesG s).map (fun j=>far n j.1 j.2 t)).sum

theorem head_rule (n:Nat) (p:Polar R) (s t:List (Polar R)) :
    raw (n+1) (p::(s++t))=near n p s t+far n p s t := by
  simp only [raw_haf,haf,holesG_append,List.map_append,List.map_map,Function.comp_def,
    add_lists,near,far]

theorem inside_cons (n:Nat) (p:Polar R) (s t:List (Polar R)) :
    inside n (p::s) t=near n p s t+inside n s (p::t) := by
  simp only [inside,pairs,near,List.map_append,List.map_map,Function.comp_def,add_lists,
    edgeW,List.cons_append,raw_move]

theorem sum_pieces {A:Type} (vs:List A) (f g:A→R) :
    (vs.map (fun a=>f a+g a)).sum=(vs.map f).sum+(vs.map g).sum := by
  induction vs with
  | nil => simp;grind
  | cons h t ih => simp [ih];grind

theorem far_cons (n:Nat) (p q:Polar R) (s t:List (Polar R)) :
    far n q s (p::t)=bondW p q*raw n (s++t)+far n q (p::s) t := by
  simp only [far,holesG,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,
    List.cons_append,raw_move]
  rw [bond_symm q p]

theorem cross_cons (n:Nat) (p:Polar R) (s t:List (Polar R)) :
    crossW n (p::s) t+near n p s t=far n p s t+crossW n s (p::t) := by
  simp only [crossW,holesG,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,far_cons]
  rw [sum_pieces];unfold near;grind

/-- Marked-slot Ward sum: m H is the sum over m possible choices of a
distinguished incident edge. Each internal bond is seen twice and every
crossing bond once. Verified with the same matrix-contracted H. -/
theorem marked_partition (n:Nat) (s t:List (Polar R)) :
    (s.length:R)*raw (n+1) (s++t)=2*inside n s t+crossW n s t := by
  induction s generalizing t with
  | nil => simp [inside,crossW,pairs,holesG];grind
  | cons p s ih =>
    have hr:=head_rule n p s t
    have hc:=cross_cons n p s t
    have hh:=ih (p::t)
    rw [raw_move] at hh
    simp only [List.length_cons,Semiring.natCast_succ,List.cons_append,inside_cons]
    grind

/-- 4 H E[J_S²] = 2(N+1) C - m(2N-m) H when 2N slots are present;
C/H is the expected number of crossing bonds in the positive Hermitian
ensemble. This identity applies to the bona fide partial flux at arbitrary
heterogeneous valence, without a classical polyhedron/closure assumption. -/
theorem crossing_casimir (n:Nat) (s t:List (Polar R)) :
    cutFour (n+1) s t =
    2*((n+2:Int):R)*crossW n s t-(s.length:R)*(2*((n+1:Int):R)-(s.length:R))*raw (n+1) (s++t) := by
  have h:=arbitrary_cut n s t
  change _=(s.length:R)*(s.length+2:R)*raw (n+1) (s++t)-4*((n+2:Int):R)*inside n s t at h
  have hw:=marked_partition n s t
  grind

#print axioms marked_partition
#print axioms crossing_casimir
end LQG.Geometry.CutBondCrossings
