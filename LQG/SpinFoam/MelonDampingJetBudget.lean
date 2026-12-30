import LQG.SpinFoam.MelonDampedDerivativeAlgebra

/-! Bell-jet budget for the regular phase chart damping powers.
Each ordinary derivative of r^n can be written as a finite sum
over ordered positive derivative slots. A term with l slots has
falling(n,l) r^(n-l) times l derivatives of r. If each nonzero
derivative slot costs O(1-r), the checked scalar damping estimate
controls that term uniformly in n. This file verifies the actual
slot recurrence, falling coefficients, and all termwise budgets;
the HasDerivAt attachment to the physical modulus is separate. -/
namespace LQG.SpinFoam.DampedDerivative

def falling (n : Nat) : Nat→Nat
  | 0=>1
  | k+1=>falling n k*(n-k)

theorem falling_le_power (n k : Nat) : falling n k≤n^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [falling,Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

theorem falling_zero_above (n k : Nat) (h : n<k) : falling n k=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [falling]
    by_cases K:n<k
    · rw [ih K,Nat.zero_mul]
    · have E:n=k := by omega
      rw [E,Nat.sub_self,Nat.mul_zero]

/-- Repeated outer derivative adds a new first-order factor;
differentiating an existing factor increments one of its slots. -/
def incrementSlots : List Nat→List (List Nat)
  | []=>[]
  | x::xs => ((x+1)::xs)::((incrementSlots xs).map (fun ys=>x::ys))

def bellStep (xs : List Nat) : List (List Nat) := (1::xs)::incrementSlots xs

def bellTerms : Nat→List (List Nat)
  | 0=>[[]]
  | k+1 => (bellTerms k).flatMap bellStep

theorem increment_slots_length (xs ys : List Nat) (h : ys∈incrementSlots xs) :
    ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => simp [incrementSlots] at h
  | cons x xs ih =>
    simp only [incrementSlots,List.mem_cons,List.mem_map] at h
    rcases h with H|⟨z,hz,rfl⟩
    · subst ys;rfl
    · simp only [List.length_cons,ih z hz]

theorem increment_slots_sum (xs ys : List Nat) (h : ys∈incrementSlots xs) :
    ys.sum=xs.sum+1 := by
  induction xs generalizing ys with
  | nil => simp [incrementSlots] at h
  | cons x xs ih =>
    simp only [incrementSlots,List.mem_cons,List.mem_map] at h
    rcases h with H|⟨z,hz,rfl⟩
    · subst ys;simp only [List.sum_cons];omega
    · simp only [List.sum_cons,ih z hz];omega

theorem increment_slots_positive (xs ys : List Nat) (h : ys∈incrementSlots xs)
    (pos : ∀x∈xs,0<x) : ∀y∈ys,0<y := by
  induction xs generalizing ys with
  | nil => simp [incrementSlots] at h
  | cons x xs ih =>
    simp only [incrementSlots,List.mem_cons,List.mem_map] at h
    rcases h with H|⟨z,hz,rfl⟩
    · subst ys
      intro y hy
      rcases List.mem_cons.mp hy with h|h
      · omega
      · exact pos y (List.mem_cons_of_mem _ h)
    · intro y hy
      rcases List.mem_cons.mp hy with hy|hy
      · subst y;exact pos x (List.mem_cons_self ..)
      · exact ih z hz (fun y hy=>pos y (List.mem_cons_of_mem _ hy)) y hy

theorem bell_step_sum (xs ys : List Nat) (h : ys∈bellStep xs) :
    ys.sum=xs.sum+1 := by
  simp only [bellStep,List.mem_cons] at h
  rcases h with H|H
  · subst ys;simp only [List.sum_cons];omega
  · exact increment_slots_sum xs ys H

theorem bell_step_positive (xs ys : List Nat) (h : ys∈bellStep xs)
    (pos : ∀x∈xs,0<x) : ∀y∈ys,0<y := by
  simp only [bellStep,List.mem_cons] at h
  rcases h with H|H
  · subst ys
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · decide
    · exact pos y hy
  · exact increment_slots_positive xs ys H pos

theorem bell_terms_sum (k : Nat) (xs : List Nat) (h : xs∈bellTerms k) :
    xs.sum=k := by
  induction k generalizing xs with
  | zero => simp [bellTerms] at h;subst xs;rfl
  | succ k ih =>
    rw [bellTerms,List.mem_flatMap] at h
    obtain ⟨ys,hy,hx⟩:=h
    rw [bell_step_sum ys xs hx,ih ys hy]

theorem bell_terms_positive (k : Nat) (xs : List Nat) (h : xs∈bellTerms k) :
    ∀x∈xs,0<x := by
  induction k generalizing xs with
  | zero => simp [bellTerms] at h;subst xs;simp
  | succ k ih =>
    rw [bellTerms,List.mem_flatMap] at h
    obtain ⟨ys,hy,hx⟩:=h
    exact bell_step_positive ys xs hx (ih ys hy)

theorem length_le_positive_sum (xs : List Nat) (h : ∀x∈xs,0<x) :
    xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have H:=h x (List.mem_cons_self ..)
    have A:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem bell_terms_length (k : Nat) (xs : List Nat) (h : xs∈bellTerms k) :
    xs.length≤k := by
  rw [←bell_terms_sum k xs h]
  exact length_le_positive_sum xs (bell_terms_positive k xs h)

theorem increment_slot_count (xs : List Nat) : (incrementSlots xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [incrementSlots,List.length_cons,List.length_map,ih]

theorem bell_step_count (xs : List Nat) : (bellStep xs).length=xs.length+1 := by
  simp only [bellStep,List.length_cons,increment_slot_count]

open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]
attribute [local instance] Semiring.natCast

theorem list_product_nonnegative (f : Nat→R) (xs : List Nat)
    (h : ∀i∈xs,0≤f i) : 0≤(xs.map f).prod := by
  induction xs with
  | nil => exact OrderedRing.zero_le_one
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact OrderedRing.mul_nonneg (h x (List.mem_cons_self ..)) (ih (fun i hi=>h i (List.mem_cons_of_mem _ hi)))

theorem list_product_power_bound (f : Nat→R) (xs : List Nat) (B : R) (hB:0≤B)
    (hn : ∀i∈xs,0≤f i) (h : ∀i∈xs,f i≤B) :
    (xs.map f).prod≤B^xs.length := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Semiring.pow_zero,le_refl]
  | cons x xs ih =>
    have X:=h x (List.mem_cons_self ..)
    have X0:=hn x (List.mem_cons_self ..)
    have J:=ih (fun i hi=>hn i (List.mem_cons_of_mem _ hi)) (fun i hi=>h i (List.mem_cons_of_mem _ hi))
    have A:=OrderedRing.mul_le_mul_of_nonneg_left J X0
    have C:=OrderedRing.mul_le_mul_of_nonneg_right X (pow_nonnegative B hB xs.length)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Semiring.pow_succ]
    exact IsPreorder.le_trans _ _ _ A (by simpa only [CommSemiring.mul_comm] using C)

def jetTerm (n : Nat) (r : R) (f : Nat→R) (xs : List Nat) : R :=
  (falling n xs.length:R)*r^(n-xs.length)*(xs.map f).prod

def jetConstant (C : R) (xs : List Nat) : R := (2*(xs.length:R)*C)^xs.length

theorem jet_term_budget (r δ C : R) (hr : 0≤r) (h1:r≤1) (hd:δ=1-r)
    (hC:0≤C) (n : Nat) (f:Nat→R) (xs : List Nat)
    (hf : ∀i∈xs,0≤f i) (hb : ∀i∈xs,f i≤C*δ) :
    jetTerm n r f xs ≤ jetConstant C xs := by
  let l:=xs.length
  have d0:0≤δ := by grind
  have cd0:=OrderedRing.mul_nonneg hC d0
  have f0:=list_product_nonnegative f xs hf
  have F:=list_product_power_bound f xs (C*δ) cd0 hf hb
  by_cases hN:n<l
  · have Z:falling n xs.length=0 := falling_zero_above n _ hN
    unfold jetTerm jetConstant
    rw [Z,Semiring.natCast_zero,Semiring.zero_mul,Semiring.zero_mul]
    have l0:0≤(xs.length:R) := by
      simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_le_natCast_of_le (R:=R) 0 xs.length (Nat.zero_le _))
    exact pow_nonnegative _ (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) l0) hC) _
  · by_cases hL:l=0
    · have E:xs=[] := List.length_eq_zero_iff.mp hL
      subst xs
      simp only [jetTerm,jetConstant,List.length_nil,falling,List.map_nil,List.prod_nil,
        Nat.sub_zero,Semiring.natCast_one,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one]
      exact pow_le_one r hr h1 n
    · have lpos:0<l := by omega
      have ln:l≤n := by omega
      have P:=damped_power_uniform r δ hr h1 hd n l lpos ln
      have M:=OrderedRing.natCast_le_natCast_of_le (R:=R) (falling n l) (n^l) (falling_le_power n l)
      rw [Semiring.natCast_pow] at M
      have fall0:0≤(falling n l:R) := by
        simpa only [Semiring.natCast_zero] using
          (OrderedRing.natCast_le_natCast_of_le (R:=R) 0 (falling n l) (Nat.zero_le _))
      have Z0:=pow_nonnegative r hr (n-l)
      have Q0:=OrderedRing.mul_nonneg fall0 Z0
      have Q:=OrderedRing.mul_le_mul_of_nonneg_left F Q0
      have U:=OrderedRing.mul_le_mul_of_nonneg_right M Z0
      have U':=(OrderedRing.mul_le_mul_of_nonneg_right U (pow_nonnegative (C*δ) cd0 l))
      have V:=OrderedRing.mul_le_mul_of_nonneg_left P (pow_nonnegative C hC l)
      calc
        jetTerm n r f xs ≤ (falling n l:R)*r^(n-l)*(C*δ)^l := Q
        _ ≤ (n:R)^l*r^(n-l)*(C*δ)^l := U'
        _ = C^l*(((n:R)*δ)^l*r^(n-l)) := by
          rw [CommSemiring.mul_pow,CommSemiring.mul_pow]
          grind
        _ ≤ C^l*(2*(l:R))^l := V
        _ = jetConstant C xs := by
          change C^l*(2*(l:R))^l=((2*(l:R))*C)^l
          rw [CommSemiring.mul_pow (2*(l:R)) C l]
          grind

#print axioms bell_terms_sum
#print axioms bell_terms_positive
#print axioms bell_terms_length
#print axioms jet_term_budget
end LQG.SpinFoam.DampedDerivative
