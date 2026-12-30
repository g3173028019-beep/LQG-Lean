import LQG.SpinFoam.MelonDampingJetBudget

/-! Exact ordinary derivative expansion in a commutative
differential ring. The checked Bell slot list includes every
multiplicity (ordered differentiation paths), so there are no
unproved Faà di Bruno coefficients. Applied to smooth scalar
functions of one physical chart phase, the abstract derivative
law yields precisely the terms controlled by MelonDampingJetBudget. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast

structure DiffLaw (R : Type) [CommRing R] where
  D : R→R
  add : ∀x y,D (x+y)=D x+D y
  mul : ∀x y,D (x*y)=D x*y+x*D y
  nat : ∀n:Nat,D (n:R)=0

theorem DiffLaw.zero (D : DiffLaw R) : D.D 0=0 := by
  simpa only [Semiring.natCast_zero] using D.nat 0

theorem DiffLaw.one (D : DiffLaw R) : D.D 1=0 := by
  simpa only [Semiring.natCast_one] using D.nat 1

theorem DiffLaw.power (D : DiffLaw R) (r : R) (n : Nat) :
    D.D (r^n)=(n:R)*r^(n-1)*D.D r := by
  induction n with
  | zero =>
    simp only [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,D.one]
  | succ n ih =>
    rw [Semiring.pow_succ,D.mul,ih]
    by_cases h:n=0
    · subst n
      simp only [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,Semiring.natCast_succ]
      grind
    · have E:n-1+1=n := by omega
      have P:r^(n-1)*r=r^n := by rw [←Semiring.pow_succ,E]
      have N:n+1-1=n := by omega
      rw [N,Semiring.natCast_succ]
      calc
        _ = ((n:R)*(r^(n-1)*r))*D.D r+r^n*D.D r := by grind
        _ = _ := by rw [P];grind

def iterates (D : DiffLaw R) (r : R) : Nat→R
  | 0=>r
  | n+1=>D.D (iterates D r n)

theorem iterates_succ (D : DiffLaw R) (r : R) (n : Nat) :
    D.D (iterates D r n)=iterates D r (n+1) := rfl

theorem DiffLaw.sum (D : DiffLaw R) (xs : List R) :
    D.D xs.sum=(xs.map D.D).sum := by
  induction xs with
  | nil => exact D.zero
  | cons x xs ih =>
    simp only [List.sum_cons,D.add,List.map_cons,ih]

theorem list_sum_mul_left (c : R) (xs : List R) :
    c*xs.sum=(xs.map (fun x=>c*x)).sum := by
  induction xs with
  | nil => simp only [List.sum_nil,List.map_nil,Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons,Semiring.left_distrib,ih]

theorem list_prod_insert (f : Nat→R) (x : Nat) (xs : List Nat) :
    ((x::xs).map f).prod=f x*(xs.map f).prod := rfl

/-- Derivative of a product of existing derivative slots: increment
one and only one slot, retaining duplicate terms with multiplicity. -/
theorem DiffLaw.slot_product (D : DiffLaw R) (r : R) (xs : List Nat) :
    D.D ((xs.map (iterates D r)).prod)=
      ((incrementSlots xs).map (fun ys=>(ys.map (iterates D r)).prod)).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,incrementSlots,List.sum_nil,D.one]
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,D.mul,iterates_succ,ih]
    simp only [incrementSlots,List.map_cons,List.sum_cons]
    rw [List.prod_cons,List.map_map]
    have E : (fun ys:List Nat=>((x::ys).map (iterates D r)).prod)=
        fun ys=>iterates D r x*(ys.map (iterates D r)).prod := by
      funext ys;rfl
    change iterates D r (x+1)*(xs.map (iterates D r)).prod+
      iterates D r x*((incrementSlots xs).map (fun ys=>(ys.map (iterates D r)).prod)).sum =
      iterates D r (x+1)*(xs.map (iterates D r)).prod+
      ((incrementSlots xs).map (fun ys=>((x::ys).map (iterates D r)).prod)).sum
    rw [E,list_sum_mul_left,List.map_map]
    rfl

def formalJetTerm (D : DiffLaw R) (r : R) (n : Nat) (xs : List Nat) : R :=
  (falling n xs.length:R)*r^(n-xs.length)*(xs.map (iterates D r)).prod

theorem D_formal_jet_zero_above (D : DiffLaw R) (r : R) (n : Nat) (xs : List Nat)
    (h : n<xs.length) : formalJetTerm D r n xs=0 := by
  unfold formalJetTerm
  rw [falling_zero_above n _ h,Semiring.natCast_zero,Semiring.zero_mul,Semiring.zero_mul]

/-- Exact contribution of differentiating the power r^(n-length).
For the formal slot recurrence, falling coefficients automatically
kill the new term when length is already n. -/
theorem DiffLaw.outer_slot (D : DiffLaw R) (r : R) (n : Nat) (xs : List Nat) :
    (falling n xs.length:R)*D.D (r^(n-xs.length))*(xs.map (iterates D r)).prod =
      formalJetTerm D r n (1::xs) := by
  rw [D.power]
  unfold formalJetTerm
  simp only [List.length_cons,falling,Semiring.natCast_mul,List.map_cons,List.prod_cons]
  have E:n-xs.length-1=n-(xs.length+1) := by omega
  rw [E]
  have I:iterates D r 1=D.D r := rfl
  rw [I]
  grind

theorem DiffLaw.inner_slots (D : DiffLaw R) (r : R) (n : Nat) (xs : List Nat) :
    (falling n xs.length:R)*r^(n-xs.length)*D.D ((xs.map (iterates D r)).prod)=
      ((incrementSlots xs).map (formalJetTerm D r n)).sum := by
  rw [D.slot_product,list_sum_mul_left,List.map_map]
  have E : ∀ys∈incrementSlots xs,
      ((falling n xs.length:R)*r^(n-xs.length))*(ys.map (iterates D r)).prod =
        formalJetTerm D r n ys := by
    intro ys hy
    unfold formalJetTerm
    rw [increment_slots_length xs ys hy]
  apply congrArg List.sum
  exact List.map_congr_left E

theorem DiffLaw.jet_step (D : DiffLaw R) (r : R) (n : Nat) (xs : List Nat) :
    D.D (formalJetTerm D r n xs)=((bellStep xs).map (formalJetTerm D r n)).sum := by
  unfold formalJetTerm at *
  rw [D.mul,D.mul,D.nat,Semiring.zero_mul,AddCommMonoid.zero_add]
  change (falling n xs.length:R)*D.D (r^(n-xs.length))*(xs.map (iterates D r)).prod+
      (falling n xs.length:R)*r^(n-xs.length)*D.D ((xs.map (iterates D r)).prod) = _
  rw [D.outer_slot,D.inner_slots]
  rfl

theorem list_ring_sum_append (xs ys : List R) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil,AddCommMonoid.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    grind

theorem list_sum_flatMap_generic {A : Type} (f : A→List R) (xs : List A) :
    (xs.map (fun i=>(f i).sum)).sum=(xs.flatMap f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,list_ring_sum_append,ih]

theorem exact_power_jet (D : DiffLaw R) (r : R) (n k : Nat) :
    iterates D (r^n) k=((bellTerms k).map (formalJetTerm D r n)).sum := by
  induction k with
  | zero =>
    simp only [iterates,bellTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      formalJetTerm,List.length_nil,falling,Semiring.natCast_one,Nat.sub_zero,List.prod_nil,
      Semiring.one_mul,Semiring.mul_one,Semiring.add_zero]
  | succ k ih =>
    rw [←iterates_succ,ih,D.sum,List.map_map,bellTerms]
    have E : (fun xs:List Nat=>D.D (formalJetTerm D r n xs))=
        fun xs=>((bellStep xs).map (formalJetTerm D r n)).sum := by
      funext xs
      exact D.jet_step r n xs
    change (List.map (fun xs=>D.D (formalJetTerm D r n xs)) (bellTerms k)).sum=_
    rw [E,list_sum_flatMap_generic,List.map_flatMap]

#print axioms DiffLaw.power
#print axioms DiffLaw.slot_product
#print axioms DiffLaw.jet_step
#print axioms exact_power_jet
end LQG.SpinFoam.DampedDerivative
