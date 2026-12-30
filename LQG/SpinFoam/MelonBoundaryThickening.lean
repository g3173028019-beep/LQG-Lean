import LQG.SpinFoam.MelonVacuumShell

/-! Bounded-translation comparison between arbitrary fixed exterior
spins and the vacuum-exterior support. The same exterior parity patch
plus one uniform even shift sends every nonzero-rank six-tuple with
fixed boundary into the vacuum rank-one support. In the other
direction, it sends every vacuum rank-one tuple into the *maximal*
rank sector for the fixed boundary, provided its total exterior
parity is even. Both translations are injective and their total-spin
cost is fixed independently of all six internal spins. This makes
precise why changing fixed exterior labels does not alter the leading
kinematical state-counting order. It does not constrain the dynamical
amplitudes of the translated spins. -/
namespace LQG.SpinFoam.BulkParity
open ChannelArithmetic

def parityPatch (b : ExteriorLabels) : InternalBits :=
  reconstruct (exteriorOf b) ⟨false,false,false⟩

def boundaryEven (b : ExteriorLabels) : Prop := total (exteriorOf b)=false

def shiftSize (b : ExteriorLabels) : Nat :=
  2*(max (max b.b0 b.b1) (max b.b2 b.b3)+1)

def shiftInto (b : ExteriorLabels) (n : Labels) : Labels :=
  let t := shiftSize b
  let p := parityPatch b
  ⟨n.l01+t+intBit p.n01,n.l02+t+intBit p.n02,n.l03+t+intBit p.n03,
   n.l12+t+intBit p.n12,n.l13+t+intBit p.n13,n.l23+t+intBit p.n23⟩

theorem shift_bounds (b : ExteriorLabels) :
    shiftSize b%2=0 ∧ b.b0+1≤shiftSize b ∧ b.b1+1≤shiftSize b ∧
    b.b2+1≤shiftSize b ∧ b.b3+1≤shiftSize b := by
  unfold shiftSize;omega

theorem bit_value (p : Bool) : intBit p≤1 := by cases p <;> decide

theorem shift_injective (b : ExteriorLabels) {n m : Labels}
    (h : shiftInto b n=shiftInto b m) : n=m := by
  cases n
  cases m
  unfold shiftInto at h
  injection h with h0 h1 h2 h3 h4 h5
  dsimp only at h0 h1 h2 h3 h4 h5
  congr 1 <;> omega

theorem boundary_patch_nodes (b : ExteriorLabels) (h : boundaryEven b) :
    admissible (exteriorOf b) (parityPatch b) :=
  (reconstruct_admissible_iff _ _).mpr h

private theorem bool_three_translate (a c d x y z e f : Bool)
    (h : ((a ^^ c) ^^ d) = e) (k : ((x ^^ y) ^^ z) = (e ^^ f)) :
    (((a ^^ x) ^^ (c ^^ y)) ^^ (d ^^ z)) = f := by
  cases a <;> cases c <;> cases d <;> cases x <;> cases y <;> cases z <;> cases e <;> cases f <;>
    simp_all

theorem shifted_bits (b : ExteriorLabels) (n : Labels) :
    parityOf (shiftInto b n)=
    let p := parityOf n
    let q := parityPatch b
    ⟨p.n01 ^^ q.n01,p.n02 ^^ q.n02,p.n03 ^^ q.n03,
     p.n12 ^^ q.n12,p.n13 ^^ q.n13,p.n23 ^^ q.n23⟩ := by
  have hs := (shift_bounds b).1
  have hb : bit (shiftSize b)=false := (bit_eq_false _).mpr hs
  have hp (u : Bool) : bit (intBit u)=u := by cases u <;> decide
  simp [parityOf,shiftInto,bit_add,hb,hp]

theorem shift_parity_to_vacuum (b : ExteriorLabels) (n : Labels)
    (h : boundaryEven b) (p : nodeEven b n) :
    nodeEven vacuumBoundary (shiftInto b n) := by
  have N := (integer_parity b n).mp p
  have P := boundary_patch_nodes b h
  apply (integer_parity _ _).mpr
  rw [shifted_bits]
  unfold admissible at *
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact bool_three_translate _ _ _ _ _ _ _ false N.1 (by simpa using P.1)
  · exact bool_three_translate _ _ _ _ _ _ _ false N.2.1 (by simpa using P.2.1)
  · exact bool_three_translate _ _ _ _ _ _ _ false N.2.2.1 (by simpa using P.2.2.1)
  · exact bool_three_translate _ _ _ _ _ _ _ false N.2.2.2 (by simpa using P.2.2.2)

theorem shift_parity_from_vacuum (b : ExteriorLabels) (n : Labels)
    (h : boundaryEven b) (p : nodeEven vacuumBoundary n) :
    nodeEven b (shiftInto b n) := by
  have N := (integer_parity vacuumBoundary n).mp p
  have P := boundary_patch_nodes b h
  apply (integer_parity _ _).mpr
  rw [shifted_bits]
  unfold admissible at *
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact bool_three_translate _ _ _ _ _ _ false _ N.1 (by simpa using P.1)
  · exact bool_three_translate _ _ _ _ _ _ false _ N.2.1 (by simpa using P.2.1)
  · exact bool_three_translate _ _ _ _ _ _ false _ N.2.2.1 (by simpa using P.2.2.1)
  · exact bool_three_translate _ _ _ _ _ _ false _ N.2.2.2 (by simpa using P.2.2.2)

/-- Shift of one node's three internal labels. -/
private theorem translated_margin (a b c d S pa pb pc : Nat)
    (hS : d+1≤S) (ha : pa≤1) (hb : pb≤1) (hc : pc≤1)
    (M : margins a b c d 0) :
    a+S+pa≤b+S+pb+(c+S+pc) ∧
    b+S+pb≤a+S+pa+(c+S+pc) ∧
    c+S+pc≤a+S+pa+(b+S+pb) := by
  unfold margins at M
  omega

private theorem translated_saturation (a b c d S pa pb pc : Nat)
    (hS : d+1≤S) (ha : pa≤1) (hb : pb≤1) (hc : pc≤1)
    (M : margins a b c 0 0) :
    d≤a+S+pa ∧ d≤b+S+pb ∧ d≤c+S+pc ∧
    a+S+pa+d≤b+S+pb+(c+S+pc) ∧
    b+S+pb+d≤a+S+pa+(c+S+pc) ∧
    c+S+pc+d≤a+S+pa+(b+S+pb) := by
  unfold margins at M
  omega

theorem rank_positive_nodes (b : ExteriorLabels) (n : Labels)
    (h : 0<sewnRank b n) :
    0<r0 b n ∧ 0<r1 b n ∧ 0<r2 b n ∧ 0<r3 b n := by
  have H (x y : Nat) (hx : 0<x*y) : 0<x ∧ 0<y := by
    constructor
    · by_cases hz : x=0
      · simp [hz] at hx
      · omega
    · by_cases hz : y=0
      · simp [hz] at hx
      · omega
  unfold sewnRank at h
  have h1 := H _ _ h
  have h2 := H _ _ h1.1
  have h3 := H _ _ h2.1
  exact ⟨h3.1,h3.2,h2.2,h1.2⟩

theorem rank_necessary_parity (b : ExteriorLabels) (n : Labels)
    (h : 0<sewnRank b n) : nodeEven b n := by
  obtain ⟨h0,h1,h2,h3⟩ := rank_positive_nodes b n h
  unfold r0 at h0;unfold r1 at h1;unfold r2 at h2;unfold r3 at h3
  exact ⟨((rank_gt_iff ..).mp h0).1,((rank_gt_iff ..).mp h1).1,
    ((rank_gt_iff ..).mp h2).1,((rank_gt_iff ..).mp h3).1⟩

theorem positive_boundary_even (b : ExteriorLabels) (n : Labels) (h : 0<sewnRank b n) :
    boundaryEven b :=
  ((affine_lattice ..).mp ((integer_parity _ _).mp (rank_necessary_parity b n h))).1

theorem into_vacuum_support (b : ExteriorLabels) (n : Labels) (h : 0<sewnRank b n) :
    sewnRank vacuumBoundary (shiftInto b n)=1 := by
  have E := shift_parity_to_vacuum b n (positive_boundary_even b n h) (rank_necessary_parity b n h)
  have S := shift_bounds b
  obtain ⟨h0,h1,h2,h3⟩ := rank_positive_nodes b n h
  unfold r0 at h0;unfold r1 at h1;unfold r2 at h2;unfold r3 at h3
  have M0 := ((rank_gt_iff ..).mp h0).2
  have M1 := ((rank_gt_iff ..).mp h1).2
  have M2 := ((rank_gt_iff ..).mp h2).2
  have M3 := ((rank_gt_iff ..).mp h3).2
  let p := parityPatch b
  have T0 := translated_margin _ _ _ _ _ _ _ _ S.2.1 (bit_value p.n01) (bit_value p.n02) (bit_value p.n03) M0
  have T1 := translated_margin _ _ _ _ _ _ _ _ S.2.2.1 (bit_value p.n01) (bit_value p.n12) (bit_value p.n13) M1
  have T2 := translated_margin _ _ _ _ _ _ _ _ S.2.2.2.1 (bit_value p.n02) (bit_value p.n12) (bit_value p.n23) M2
  have T3 := translated_margin _ _ _ _ _ _ _ _ S.2.2.2.2 (bit_value p.n03) (bit_value p.n13) (bit_value p.n23) M3
  rw [vacuum_rank]
  have A : starTriples (shiftInto b n) := by
    unfold nodeEven vacuumBoundary at E
    unfold starTriples triple
    dsimp only at E
    refine ⟨⟨by omega,T0⟩,⟨by omega,T1⟩,⟨by omega,T2⟩,⟨by omega,T3⟩⟩
  simp [A]

theorem into_saturated_support (b : ExteriorLabels) (n : Labels)
    (hb : boundaryEven b) (h : sewnRank vacuumBoundary n=1) :
    sewnRank b (shiftInto b n)=exteriorCap b := by
  have hn : 0<sewnRank vacuumBoundary n := by omega
  have E := shift_parity_from_vacuum b n hb (rank_necessary_parity _ _ hn)
  have S := shift_bounds b
  obtain ⟨h0,h1,h2,h3⟩ := rank_positive_nodes _ _ hn
  unfold r0 vacuumBoundary at h0;unfold r1 vacuumBoundary at h1
  unfold r2 vacuumBoundary at h2;unfold r3 vacuumBoundary at h3
  have M0 := ((rank_gt_iff ..).mp h0).2
  have M1 := ((rank_gt_iff ..).mp h1).2
  have M2 := ((rank_gt_iff ..).mp h2).2
  have M3 := ((rank_gt_iff ..).mp h3).2
  let p := parityPatch b
  have T0 := translated_saturation _ _ _ _ _ _ _ _ S.2.1 (bit_value p.n01) (bit_value p.n02) (bit_value p.n03) M0
  have T1 := translated_saturation _ _ _ _ _ _ _ _ S.2.2.1 (bit_value p.n01) (bit_value p.n12) (bit_value p.n13) M1
  have T2 := translated_saturation _ _ _ _ _ _ _ _ S.2.2.2.1 (bit_value p.n02) (bit_value p.n12) (bit_value p.n23) M2
  have T3 := translated_saturation _ _ _ _ _ _ _ _ S.2.2.2.2 (bit_value p.n03) (bit_value p.n13) (bit_value p.n23) M3
  unfold nodeEven at E
  apply (tight_rank_bound_iff _ _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · exact (saturation_iff ..).mpr ⟨E.1,T0⟩
  · exact (saturation_iff ..).mpr ⟨E.2.1,T1⟩
  · exact (saturation_iff ..).mpr ⟨E.2.2.1,T2⟩
  · exact (saturation_iff ..).mpr ⟨E.2.2.2,T3⟩

def shiftCost (b : ExteriorLabels) : Nat :=
  let p := parityPatch b
  6*shiftSize b+intBit p.n01+intBit p.n02+intBit p.n03+
    intBit p.n12+intBit p.n13+intBit p.n23

theorem shift_cost_exact (b : ExteriorLabels) (n : Labels) :
    totalLabel (shiftInto b n)=totalLabel n+shiftCost b := by
  unfold totalLabel shiftInto shiftCost
  dsimp only
  omega

theorem shift_cost_bound (b : ExteriorLabels) :
    shiftCost b≤6*(shiftSize b+1) := by
  let p:=parityPatch b
  have h0:=bit_value p.n01
  have h1:=bit_value p.n02
  have h2:=bit_value p.n03
  have h3:=bit_value p.n12
  have h4:=bit_value p.n13
  have h5:=bit_value p.n23
  change 6*shiftSize b+intBit p.n01+intBit p.n02+intBit p.n03+
    intBit p.n12+intBit p.n13+intBit p.n23≤6*(shiftSize b+1)
  omega

theorem nonzero_rank_to_shifted_vacuum (b : ExteriorLabels) (n : Labels) (K : Nat)
    (h : 0<sewnRank b n) (hn : totalLabel n≤K) :
    sewnRank vacuumBoundary (shiftInto b n)=1 ∧
    totalLabel (shiftInto b n)≤K+shiftCost b := by
  exact ⟨into_vacuum_support b n h,by rw [shift_cost_exact];omega⟩

theorem vacuum_to_saturated_cutoff (b : ExteriorLabels) (n : Labels) (K : Nat)
    (hb : boundaryEven b) (h : sewnRank vacuumBoundary n=1) (hn : totalLabel n≤K) :
    sewnRank b (shiftInto b n)=exteriorCap b ∧
    totalLabel (shiftInto b n)≤K+shiftCost b := by
  exact ⟨into_saturated_support b n hb h,by rw [shift_cost_exact];omega⟩

#print axioms shift_cost_exact
#print axioms nonzero_rank_to_shifted_vacuum
#print axioms vacuum_to_saturated_cutoff
#print axioms shift_injective
#print axioms positive_boundary_even
#print axioms into_vacuum_support
#print axioms into_saturated_support
end LQG.SpinFoam.BulkParity
