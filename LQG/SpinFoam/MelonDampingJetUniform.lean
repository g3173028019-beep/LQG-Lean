import LQG.SpinFoam.MelonDampingJetExact

/-! Complete generic uniform derivative estimate at an evaluation
point of a differential commutative ring. Magnitude is a
multiplicative seminorm with triangle inequality and natural constants
preserved, as for absolute value of real smooth functions at a point.
Together with the exact Bell list this gives a uniform-in-spin
derivative bound for every fixed order, if all derivatives of the
modulus are bounded by C times its defect from one. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std

variable {R S : Type} [CommRing R] [Field S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]
attribute [local instance] Semiring.natCast

structure NormAt (R S : Type) [CommRing R] [Field S] [LE S] where
  mag : R→S
  nonnegative : ∀v,0≤mag v
  nat : ∀n:Nat,mag (n:R)=(n:S)
  mul : ∀x y,mag (x*y)=mag x*mag y
  add_le : ∀x y,mag (x+y)≤mag x+mag y

theorem NormAt.zero (M : NormAt R S) : M.mag 0=0 := by
  simpa only [Semiring.natCast_zero] using M.nat 0

theorem NormAt.one (M : NormAt R S) : M.mag 1=1 := by
  simpa only [Semiring.natCast_one] using M.nat 1

theorem NormAt.power (M : NormAt R S) (x : R) (n : Nat) :
    M.mag (x^n)=(M.mag x)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,M.one]
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ,M.mul,ih]

theorem NormAt.product (M : NormAt R S) (xs : List R) :
    M.mag xs.prod=(xs.map M.mag).prod := by
  induction xs with
  | nil => simp only [List.prod_nil,List.map_nil,M.one]
  | cons x xs ih =>
    simp only [List.prod_cons,List.map_cons,M.mul,ih]

theorem NormAt.sum_le (M : NormAt R S) (xs : List R) :
    M.mag xs.sum≤(xs.map M.mag).sum := by
  induction xs with
  | nil => simp only [List.sum_nil,List.map_nil,M.zero,le_refl]
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    have A:=M.add_le x xs.sum
    have B:=OrderedAdd.add_le_right (M.mag x) ih
    exact IsPreorder.le_trans _ _ _ A B

theorem list_sum_monotone {A : Type} (xs : List A) (f g : A→S)
    (h : ∀x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,le_refl]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have A := h x (List.mem_cons_self ..)
    have B:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have C:=OrderedAdd.add_le_left A ((xs.map f).sum)
    have E:=OrderedAdd.add_le_right (g x) B
    exact IsPreorder.le_trans _ _ _ C E

theorem norm_at_formal_term (D : DiffLaw R) (M : NormAt R S)
    (r : R) (n : Nat) (xs : List Nat) :
    M.mag (formalJetTerm D r n xs)=
      jetTerm n (M.mag r) (fun j=>M.mag (iterates D r j)) xs := by
  unfold formalJetTerm jetTerm
  rw [M.mul,M.mul,M.nat,M.power,M.product,List.map_map]
  rfl

def uniformJetConstant (C : S) (k : Nat) : S :=
  ((bellTerms k).map (jetConstant C)).sum

theorem list_mem_le_sum (i : Nat) (xs : List Nat) (hi : i∈xs) : i≤xs.sum := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with H|H
    · subst i;simp only [List.sum_cons];omega
    · have I:=ih H
      simp only [List.sum_cons]
      omega

theorem uniform_power_jet (D : DiffLaw R) (M : NormAt R S) (r : R) (n k : Nat)
    (C : S) (hC : 0≤C) (hr : M.mag r≤1)
    (hd : ∀j:Nat,0<j→j≤k→M.mag (iterates D r j)≤C*(1-M.mag r)) :
    M.mag (iterates D (r^n) k)≤uniformJetConstant C k := by
  rw [exact_power_jet D r n k]
  apply IsPreorder.le_trans _ _ _ (M.sum_le _)
  rw [List.map_map]
  unfold uniformJetConstant
  apply list_sum_monotone
  intro xs hx
  change M.mag (formalJetTerm D r n xs)≤jetConstant C xs
  rw [norm_at_formal_term]
  apply jet_term_budget (M.mag r) (1-M.mag r) C (M.nonnegative r) hr rfl hC
  · intro i hi
    exact M.nonnegative _
  · intro i hi
    have pos:=bell_terms_positive k xs hx i hi
    have le:=list_mem_le_sum i xs hi
    rw [bell_terms_sum k xs hx] at le
    exact hd i pos le

#print axioms NormAt.sum_le
#print axioms norm_at_formal_term
#print axioms uniform_power_jet
end LQG.SpinFoam.DampedDerivative
