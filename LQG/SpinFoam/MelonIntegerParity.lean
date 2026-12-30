import LQG.SpinFoam.MelonParityLattice

/-! This is the integer counterpart of the parity lattice: each doubled
spin n in the actual six-face sum has the unique representation 2k+p.
A rectangular cutoff with 2K allowed labels per face decomposes into
exactly eight independent six-dimensional K-boxes if the exterior
parity is compatible, or into no boxes otherwise. No rank or triangle
inequalities are discarded when interpreting this as a **necessary**
condition for the original amplitudes. -/
namespace LQG.SpinFoam.BulkParity

structure ExteriorLabels where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  deriving DecidableEq, Repr

structure Labels where
  l01 : Nat
  l02 : Nat
  l03 : Nat
  l12 : Nat
  l13 : Nat
  l23 : Nat
  deriving DecidableEq, Repr

def bit (n : Nat) : Bool := n % 2 == 1

def intBit : Bool → Nat
  | false => 0
  | true => 1

theorem bit_add (m n : Nat) : bit (m+n) = (bit m ^^ bit n) := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hm with hm|hm <;> rcases hn with hn|hn <;>
    simp only [bit,Nat.add_mod m n 2,hm,hn] <;> decide

theorem bit_eq_iff (m n : Nat) : bit m = bit n ↔ (m+n)%2=0 := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hm with hm|hm <;> rcases hn with hn|hn <;>
    simp only [bit,Nat.add_mod m n 2,hm,hn] <;> decide

theorem bit_eq_false (m : Nat) : bit m = false ↔ m%2=0 := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  rcases hm with hm|hm <;> simp [bit,hm]

def exteriorOf (b : ExteriorLabels) : ExteriorBits :=
  ⟨bit b.b0, bit b.b1, bit b.b2, bit b.b3⟩

def parityOf (n : Labels) : InternalBits :=
  ⟨bit n.l01,bit n.l02,bit n.l03,bit n.l12,bit n.l13,bit n.l23⟩

def nodeEven (b : ExteriorLabels) (n : Labels) : Prop :=
  (((n.l01+n.l02)+n.l03)+b.b0)%2=0 ∧
  (((n.l01+n.l12)+n.l13)+b.b1)%2=0 ∧
  (((n.l02+n.l12)+n.l23)+b.b2)%2=0 ∧
  (((n.l03+n.l13)+n.l23)+b.b3)%2=0

theorem integer_parity (b : ExteriorLabels) (n : Labels) :
    nodeEven b n ↔ admissible (exteriorOf b) (parityOf n) := by
  unfold nodeEven admissible exteriorOf parityOf
  rw [←bit_eq_iff,←bit_eq_iff,←bit_eq_iff,←bit_eq_iff]
  simp only [bit_add]

theorem exterior_even_iff (b : ExteriorLabels) :
    total (exteriorOf b) = false ↔ (((b.b0+b.b1)+b.b2)+b.b3)%2=0 := by
  rw [←bit_eq_false]
  simp [bit_add,total,exteriorOf]

def unpack (n : Labels) : Labels :=
  ⟨n.l01/2,n.l02/2,n.l03/2,n.l12/2,n.l13/2,n.l23/2⟩

def pack (p : InternalBits) (k : Labels) : Labels :=
  ⟨2*k.l01+intBit p.n01,2*k.l02+intBit p.n02,2*k.l03+intBit p.n03,
   2*k.l12+intBit p.n12,2*k.l13+intBit p.n13,2*k.l23+intBit p.n23⟩

theorem bit_pack (p : Bool) (k : Nat) : bit (2*k+intBit p)=p := by
  cases p <;> simp [bit,intBit]

theorem half_pack (p : Bool) (k : Nat) : (2*k+intBit p)/2=k := by
  cases p <;> simp [intBit] <;> omega

theorem int_pack_eq (n : Nat) : 2*(n/2)+intBit (bit n)=n := by
  have hm : n%2=0 ∨ n%2=1 := by omega
  rcases hm with hm|hm <;> simp only [bit,hm] <;> simp [intBit] <;> omega

theorem parity_pack (p : InternalBits) (k : Labels) : parityOf (pack p k)=p := by
  cases p
  simp only [parityOf,pack,bit_pack]

theorem unpack_pack (p : InternalBits) (k : Labels) : unpack (pack p k)=k := by
  cases k
  simp only [unpack,pack,half_pack]

theorem pack_unpack (n : Labels) : pack (parityOf n) (unpack n)=n := by
  cases n
  simp only [pack,parityOf,unpack,int_pack_eq]

def box (n : Labels) (K : Nat) : Prop :=
  n.l01<K ∧ n.l02<K ∧ n.l03<K ∧ n.l12<K ∧ n.l13<K ∧ n.l23<K

theorem pack_bound_iff (p : Bool) (k K : Nat) :
    2*k + intBit p < 2*K ↔ k < K := by
  cases p <;> simp [intBit] <;> omega

theorem rectangle_iff (p : InternalBits) (k : Labels) (K : Nat) :
    box (pack p k) (2*K) ↔ box k K := by
  simp only [box,pack,pack_bound_iff]

theorem unique_box_coordinates (b : ExteriorLabels) (n : Labels) (K : Nat)
    (hn : nodeEven b n ∧ box n (2*K)) :
    ∃ p k, p ∈ allowed (exteriorOf b) ∧ box k K ∧ pack p k = n ∧
      ∀ p' k', pack p' k' = n → p'=p ∧ k'=k := by
  have A := (integer_parity b n).mp hn.1
  have B : box (pack (parityOf n) (unpack n)) (2*K) := by rw [pack_unpack];exact hn.2
  refine ⟨parityOf n,unpack n,(allowed_exact _ _).mpr A,
    (rectangle_iff _ _ _).mp B,pack_unpack _,?_⟩
  intro p k h
  constructor
  · rw [←h,parity_pack]
  · rw [←h,unpack_pack]

theorem from_box_coordinates (b : ExteriorLabels) (K : Nat) (p : InternalBits) (k : Labels)
    (hp : p ∈ allowed (exteriorOf b)) (hk : box k K) :
    nodeEven b (pack p k) ∧ box (pack p k) (2*K) := by
  refine ⟨(integer_parity _ _).mpr ?_,(rectangle_iff _ _ _).mpr hk⟩
  rw [parity_pack]
  exact (allowed_exact _ _).mp hp

#print axioms integer_parity
#print axioms exterior_even_iff
#print axioms unique_box_coordinates
#print axioms from_box_coordinates
end LQG.SpinFoam.BulkParity
