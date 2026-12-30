import LQG.SpinFoam.MelonDampingJetUniform

/-! Ordinary Leibniz expansion and uniform product-jet estimate.
A physical vacuum Gauss chart has four or six cycle fugacities;
after extracting their Fourier phases the damping factor is a
product of their radial powers. Bounds for each power extend to
the whole product, uniformly in every unbounded chart spin, with
a separate smooth compact weight allowed as an extra factor.
The abstract algebra is checked by stock Lean. -/
namespace LQG.SpinFoam.DampedDerivative

def pairStep (p : Nat×Nat) : List (Nat×Nat) := [(p.1+1,p.2),(p.1,p.2+1)]

def pairTerms : Nat→List (Nat×Nat)
  | 0=>[(0,0)]
  | k+1=>(pairTerms k).flatMap pairStep

theorem pair_terms_order (k : Nat) (p : Nat×Nat) (h : p∈pairTerms k) :
    p.1+p.2=k := by
  induction k generalizing p with
  | zero => simp [pairTerms] at h;subst p;rfl
  | succ k ih =>
    rw [pairTerms,List.mem_flatMap] at h
    obtain ⟨q,hq,hp⟩:=h
    have E:=ih q hq
    simp [pairStep] at hp
    rcases hp with rfl|rfl <;> simp only <;> omega

theorem pair_step_count (xs : List (Nat×Nat)) :
    (xs.flatMap pairStep).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.flatMap_cons,List.length_append,pairStep,List.length_cons,List.length_nil,ih]
    omega

theorem pair_count (k : Nat) : (pairTerms k).length=2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pairTerms,pair_step_count,ih,Nat.pow_succ,Nat.mul_comm]

open Lean.Grind Std
variable {R S : Type} [CommRing R] [Field S] [LE S] [LT S] [LawfulOrderLT S]
  [IsLinearOrder S] [OrderedRing S]
attribute [local instance] Semiring.natCast

def productTerm (D : DiffLaw R) (a b : R) (p : Nat×Nat) : R :=
  iterates D a p.1*iterates D b p.2

theorem pair_term_derivative (D : DiffLaw R) (a b : R) (p : Nat×Nat) :
    D.D (productTerm D a b p)=((pairStep p).map (productTerm D a b)).sum := by
  unfold productTerm pairStep
  rw [D.mul,iterates_succ,iterates_succ]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]

theorem exact_product_jet (D : DiffLaw R) (a b : R) (k : Nat) :
    iterates D (a*b) k=((pairTerms k).map (productTerm D a b)).sum := by
  induction k with
  | zero =>
    simp only [iterates,pairTerms,productTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
  | succ k ih =>
    rw [←iterates_succ,ih,D.sum,List.map_map,pairTerms]
    have E : (fun p:Nat×Nat=>D.D (productTerm D a b p))=
        fun p=>((pairStep p).map (productTerm D a b)).sum := by
      funext p
      exact pair_term_derivative D a b p
    change (List.map (fun p=>D.D (productTerm D a b p)) (pairTerms k)).sum=_
    rw [E,list_sum_flatMap_generic,List.map_flatMap]

theorem constant_sum_length {A : Type} (c : S) (xs : List A) :
    (xs.map (fun _=>c)).sum=(xs.length:S)*c := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Semiring.natCast_succ]
    grind

theorem mag_binary_jet_bound (D : DiffLaw R) (M : NormAt R S)
    (a b : R) (A B : S) (hA:0≤A) (hB:0≤B) (k : Nat)
    (ha : ∀j≤k,M.mag (iterates D a j)≤A)
    (hb : ∀j≤k,M.mag (iterates D b j)≤B) :
    M.mag (iterates D (a*b) k)≤((2^k:Nat):S)*A*B := by
  rw [exact_product_jet]
  apply IsPreorder.le_trans _ _ _ (M.sum_le _)
  rw [List.map_map]
  have H : ((pairTerms k).map (fun p=>M.mag (productTerm D a b p))).sum≤
      ((pairTerms k).map (fun _=>A*B)).sum := by
    apply list_sum_monotone
    intro p hp
    have E:=pair_terms_order k p hp
    rw [productTerm,M.mul]
    have A':p.1≤k := by omega
    have B':p.2≤k := by omega
    have J:=OrderedRing.mul_le_mul_of_nonneg_right (ha p.1 A') (M.nonnegative (iterates D b p.2))
    have K:=OrderedRing.mul_le_mul_of_nonneg_left (hb p.2 B') hA
    exact IsPreorder.le_trans _ _ _ J K
  change ((pairTerms k).map (fun p=>M.mag (productTerm D a b p))).sum≤_
  apply IsPreorder.le_trans _ _ _ H
  rw [constant_sum_length,pair_count]
  grind

theorem two_pow_monotone_nat (j k : Nat) (h:j≤k) : 2^j≤2^k := by
  induction k with
  | zero =>
    have J:j=0 := by omega
    subst j
    exact Nat.le_refl _
  | succ k ih =>
    by_cases J:j≤k
    · exact Nat.le_trans (ih J) (by rw [Nat.pow_succ];omega)
    · have E:j=k+1 := by omega
      subst j
      exact Nat.le_refl _

theorem mag_binary_jets_all (D : DiffLaw R) (M : NormAt R S)
    (a b : R) (A B : S) (hA:0≤A) (hB:0≤B) (k : Nat)
    (ha : ∀j≤k,M.mag (iterates D a j)≤A)
    (hb : ∀j≤k,M.mag (iterates D b j)≤B) :
    ∀j≤k,M.mag (iterates D (a*b) j)≤((2^k:Nat):S)*A*B := by
  intro j hj
  have H:=mag_binary_jet_bound D M a b A B hA hB j
    (fun i hi=>ha i (Nat.le_trans hi hj)) (fun i hi=>hb i (Nat.le_trans hi hj))
  have P:=OrderedRing.natCast_le_natCast_of_le (R:=S) (2^j) (2^k) (two_pow_monotone_nat j k hj)
  have Q:=OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right P hA) hB
  exact IsPreorder.le_trans _ _ _ H Q

def productJetConstant (B : S) (k L : Nat) : S :=
  (((2^k:Nat):S)*B)^L

theorem mag_derivative_one (D : DiffLaw R) (M : NormAt R S) (n : Nat) :
    M.mag (iterates D (1:R) n)≤1 := by
  cases n with
  | zero => simp only [iterates,M.one,le_refl]
  | succ n =>
    have H : iterates D (1:R) (n+1)=0 := by
      induction n with
      | zero => exact D.one
      | succ n ih => rw [iterates,ih,D.zero]
    rw [H,M.zero]
    exact OrderedRing.zero_le_one

theorem uniform_product_jets (D : DiffLaw R) (M : NormAt R S)
    (xs : List R) (B : S) (hB:0≤B) (k : Nat)
    (h : ∀x∈xs,∀j≤k,M.mag (iterates D x j)≤B) :
    ∀j≤k,M.mag (iterates D xs.prod j)≤productJetConstant B k xs.length := by
  induction xs with
  | nil =>
    intro j _
    simp only [List.prod_nil,productJetConstant,List.length_nil,Semiring.pow_zero]
    exact mag_derivative_one D M j
  | cons x xs ih =>
    have X:=h x (List.mem_cons_self ..)
    have J:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have C0:0≤productJetConstant B k xs.length := by
      unfold productJetConstant
      have P:0≤((2^k:Nat):S) := by
        simpa only [Semiring.natCast_zero] using
          (OrderedRing.natCast_le_natCast_of_le (R:=S) 0 (2^k) (Nat.zero_le _))
      exact pow_nonnegative _ (OrderedRing.mul_nonneg P hB) _
    intro j hj
    simp only [List.prod_cons]
    have H:=mag_binary_jets_all D M x xs.prod B (productJetConstant B k xs.length) hB C0 k X J j hj
    change M.mag (iterates D (x*xs.prod) j)≤productJetConstant B k (xs.length+1)
    apply IsPreorder.le_trans _ _ _ H
    unfold productJetConstant
    rw [Semiring.pow_succ]
    grind

#print axioms pair_terms_order
#print axioms pair_count
#print axioms exact_product_jet
#print axioms mag_binary_jet_bound
#print axioms uniform_product_jets
end LQG.SpinFoam.DampedDerivative
