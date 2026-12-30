import LQG.SpinFoam.MelonPhaseProductJet
import LQG.SpinFoam.MelonQuadraticLossDifferential

/-! The derivative-loss comparison is stable under the actual
triangle/square products of reduced face moduli. If each factor
has 0≤r≤1 and |D^j r|≤C(1-r) for positive phase derivative order
j≤k, every differentiated product term contains a differentiated
factor; its loss is bounded by 1−the whole product. The exact
Leibniz list gives a uniform constant with no uniform radial
gap. This is what permits applying the damping-power theorem to
the physical cycle multipliers rather than independently replacing
the six actual returns by dummy radial variables. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
variable {R S : Type} [CommRing R] [Field S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]
attribute [local instance] Semiring.natCast

theorem loss_product_compare (a b : S) (a0:0≤a) (a1:a≤1) (b0:0≤b) (b1:b≤1) :
    0≤a*b ∧ a*b≤1 ∧ 1-a≤1-a*b ∧ 1-b≤1-a*b := by
  have P:=OrderedRing.mul_nonneg a0 b0
  have A:=OrderedRing.mul_le_mul_of_nonneg_left b1 a0
  have B:=OrderedRing.mul_le_mul_of_nonneg_right a1 b0
  constructor
  · exact P
  · constructor
    · grind
    · constructor <;> grind

def derivativeLossBound (D : DiffLaw R) (M : NormAt R S) (r : R) (C : S) (k : Nat) : Prop :=
  M.mag r≤1 ∧ ∀j:Nat,0<j→j≤k→M.mag (iterates D r j)≤C*(1-M.mag r)

theorem derivative_loss_coarse (D : DiffLaw R) (M : NormAt R S) (r : R) (C : S) (k : Nat)
    (C1:1≤C) (h:derivativeLossBound D M r C k) :
    ∀j≤k,M.mag (iterates D r j)≤C := by
  intro j hj
  cases j with
  | zero => exact IsPreorder.le_trans _ _ _ h.1 C1
  | succ j =>
    have H:=h.2 (j+1) (by omega) hj
    have C0:0≤C := IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one C1
    have B := OrderedRing.mul_le_mul_of_nonneg_left
      (by have H:=M.nonnegative r;grind : 1-M.mag r≤1) C0
    exact IsPreorder.le_trans _ _ _ H (by simpa only [Semiring.mul_one] using B)

theorem derivative_loss_binary (D : DiffLaw R) (M : NormAt R S) (r s : R) (C B : S) (k : Nat)
    (C1:1≤C) (B1:1≤B)
    (hr:derivativeLossBound D M r C k) (hs:derivativeLossBound D M s B k) :
    derivativeLossBound D M (r*s) (((2^k:Nat):S)*C*B) k := by
  have C0:0≤C := IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one C1
  have B0:0≤B := IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one B1
  have H:=loss_product_compare (M.mag r) (M.mag s) (M.nonnegative r) hr.1 (M.nonnegative s) hs.1
  constructor
  · rw [M.mul]
    exact H.2.1
  · intro j jpos jle
    rw [exact_product_jet]
    apply IsPreorder.le_trans _ _ _ (M.sum_le _)
    rw [List.map_map]
    have K : ((pairTerms j).map (fun p=>M.mag (productTerm D r s p))).sum≤
        ((pairTerms j).map (fun _=>C*B*(1-M.mag (r*s)))).sum := by
      apply list_sum_monotone
      intro p hp
      have P:=pair_terms_order j p hp
      have p0:p.1≤k := by omega
      have p1:p.2≤k := by omega
      rw [productTerm,M.mul,M.mul]
      by_cases h:p.1=0
      · have pos:0<p.2 := by omega
        have R:=derivative_loss_coarse D M r C k C1 hr p.1 p0
        have S:=hs.2 p.2 pos p1
        have A:=OrderedRing.mul_le_mul_of_nonneg_right R (M.nonnegative (iterates D s p.2))
        have J:=OrderedRing.mul_le_mul_of_nonneg_left S C0
        have E:=OrderedRing.mul_le_mul_of_nonneg_left H.2.2.2 (OrderedRing.mul_nonneg C0 B0)
        apply IsPreorder.le_trans _ _ _ A
        apply IsPreorder.le_trans _ _ _ J
        grind
      · have pos:0<p.1 := by omega
        have R:=hr.2 p.1 pos p0
        have S:=derivative_loss_coarse D M s B k B1 hs p.2 p1
        have A:=OrderedRing.mul_le_mul_of_nonneg_right R (M.nonnegative (iterates D s p.2))
        have J:=OrderedRing.mul_le_mul_of_nonneg_left S
          (OrderedRing.mul_nonneg C0 (by have E:=hr.1;grind : 0≤1-M.mag r))
        have E:=OrderedRing.mul_le_mul_of_nonneg_left H.2.2.1 (OrderedRing.mul_nonneg C0 B0)
        apply IsPreorder.le_trans _ _ _ A
        apply IsPreorder.le_trans _ _ _ J
        grind
    change ((pairTerms j).map (fun p=>M.mag (productTerm D r s p))).sum≤_
    apply IsPreorder.le_trans _ _ _ K
    rw [constant_sum_length,pair_count]
    have P:=OrderedRing.natCast_le_natCast_of_le (R:=S) (2^j) (2^k) (two_pow_monotone_nat j k jle)
    have loss0:0≤1-M.mag (r*s) := by rw [M.mul];have J:=H.2.1;grind
    have Q:=OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right P C0) B0) loss0
    grind

def cycleLossConstant (C : S) (k L : Nat) : S := (((2^k:Nat):S)*C)^L

theorem cycle_loss_constant_at_least_one (C : S) (C1:1≤C) (k L : Nat) :
    1≤cycleLossConstant C k L := by
  have P : 1≤((2^k:Nat):S) := by
    have N:1≤2^k := Nat.one_le_pow _ _ (by decide)
    simpa only [Semiring.natCast_one] using (OrderedRing.natCast_le_natCast_of_le (R:=S) 1 (2^k) N)
  have C0:0≤C := IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one C1
  have H:=OrderedRing.mul_le_mul_of_nonneg_right P C0
  have B:1≤((2^k:Nat):S)*C := by grind
  unfold cycleLossConstant
  have Q:=power_monotone (1:S) (((2^k:Nat):S)*C) OrderedRing.zero_le_one B L
  have E:(1:S)^L=1 := by
    clear Q
    induction L with
    | zero => rw [Semiring.pow_zero]
    | succ L ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
  simpa only [E] using Q

/-- A finite list includes each physical face in its cut incidence;
for triangle/square multipliers the actual list length is three/four. -/
theorem derivative_loss_cycle (D : DiffLaw R) (M : NormAt R S) (xs : List R)
    (C : S) (C1:1≤C) (k : Nat)
    (h:∀r∈xs,derivativeLossBound D M r C k) :
    derivativeLossBound D M xs.prod (cycleLossConstant C k xs.length) k := by
  induction xs with
  | nil =>
    simp only [List.prod_nil,List.length_nil,cycleLossConstant,Semiring.pow_zero]
    constructor
    · rw [M.one];exact le_refl _
    · intro j jp jl
      rw [iterates_one_positive_order D j jp,M.zero,M.one]
      grind
  | cons x xs ih =>
    have A:=h x (List.mem_cons_self ..)
    have B:=ih (fun r hr=>h r (List.mem_cons_of_mem _ hr))
    have H:=derivative_loss_binary D M x xs.prod C (cycleLossConstant C k xs.length) k C1
      (cycle_loss_constant_at_least_one C C1 k xs.length) A B
    simp only [List.prod_cons,List.length_cons]
    have E : cycleLossConstant C k (xs.length+1)=
        ((2^k:Nat):S)*C*cycleLossConstant C k xs.length := by
      unfold cycleLossConstant
      rw [Semiring.pow_succ]
      grind
    rw [E]
    exact H

#print axioms loss_product_compare
#print axioms derivative_loss_binary
#print axioms derivative_loss_cycle
end LQG.SpinFoam.DampedDerivative
