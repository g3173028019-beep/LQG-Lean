import LQG.SpinFoam.MelonCycleRelation

/-! Every proper set of the seven vacuum cycle generators is primitive
inside the even-node lattice. In the full signed edge lattice its
quotient may have torsion, but that torsion has exponent two:
if an integer multiple k n is in the partial cycle span and k≠0,
then already 2 n is in that span. This is the arithmetic reason that
disconnected intersections of the cycle phase constraints have
only binary components; no higher-root branch multiplicities arise
from this incidence. -/
namespace LQG.SpinFoam.BulkParity

def scaleSigned (k : Int) (n : SignedLabels) : SignedLabels :=
  ⟨k*n.l01,k*n.l02,k*n.l03,k*n.l12,k*n.l13,k*n.l23⟩

def scaleCycles (k : Int) (c : SignedCycles) : SignedCycles :=
  ⟨k*c.a0,k*c.a1,k*c.a2,k*c.a3,k*c.b0,k*c.b1,k*c.b2⟩

def liesIn (S : Fin 7→Bool) (c : SignedCycles) : Prop :=
  ∀i, S i=false→signedWeight c i=0

def inSpan (S : Fin 7→Bool) (n : SignedLabels) : Prop :=
  ∃ c : SignedCycles,liesIn S c ∧ signedCycleMap c=n

theorem scaled_map (k : Int) (c : SignedCycles) :
    signedCycleMap (scaleCycles k c)=scaleSigned k (signedCycleMap c) := by
  cases c
  unfold signedCycleMap scaleCycles scaleSigned
  simp only [Int.mul_add]

theorem scale_signed_comm (k l : Int) (n : SignedLabels) :
    scaleSigned k (scaleSigned l n)=scaleSigned l (scaleSigned k n) := by
  cases n
  unfold scaleSigned
  simp only [←Int.mul_assoc]
  rw [Int.mul_comm k l]

theorem scaled_weight (k : Int) (c : SignedCycles) (i : Fin 7) :
    signedWeight (scaleCycles k c) i=k*signedWeight c i := by
  unfold signedWeight scaleCycles
  by_cases h0 : i.val=0
  · simp [h0]
  · by_cases h1 : i.val=1
    · simp [h0,h1]
    · by_cases h2 : i.val=2
      · simp [h0,h1,h2]
      · by_cases h3 : i.val=3
        · simp [h0,h1,h2,h3]
        · by_cases h4 : i.val=4
          · simp [h0,h1,h2,h3,h4]
          · by_cases h5 : i.val=5
            · simp [h0,h1,h2,h3,h4,h5]
            · simp [h0,h1,h2,h3,h4,h5]

theorem scaled_lies_in (S : Fin 7→Bool) (k : Int) (c : SignedCycles) (hc : liesIn S c) :
    liesIn S (scaleCycles k c) := by
  intro i hi
  rw [scaled_weight,hc i hi,Int.mul_zero]

theorem double_even (n : SignedLabels) : evenNodes (scaleSigned 2 n) := by
  unfold evenNodes scaleSigned
  dsimp only
  omega

theorem multiples_support (S : Fin 7→Bool) (n : SignedLabels) (i : Fin 7) (hi : S i=false)
    (k : Int) (hk : k≠0) (h : inSpan S (scaleSigned k n)) :
    inSpan S (scaleSigned 2 n) := by
  obtain ⟨c,hc,E⟩ := h
  obtain ⟨d,di,D,_⟩ := any_omitted_integral_basis (scaleSigned 2 n) i (double_even n)
  have C : signedCycleMap (scaleCycles 2 c)=signedCycleMap (scaleCycles k d) := by
    rw [scaled_map,scaled_map,E,D,scale_signed_comm]
  have H := omitted_independence (scaleCycles 2 c) (scaleCycles k d) i
    (by rw [scaled_weight,hc i hi,Int.mul_zero]) (by rw [scaled_weight,di,Int.mul_zero]) C
  refine ⟨d,?_,D⟩
  intro j hj
  have he := congrArg (fun c=>signedWeight c j) H
  simp only [scaled_weight,hc j hj,Int.mul_zero] at he
  rcases Int.mul_eq_zero.mp he.symm with h|h
  · exact False.elim (hk h)
  · exact h

theorem primitive_within_even (S : Fin 7→Bool) (n : SignedLabels) (i : Fin 7) (hi : S i=false)
    (k : Int) (hk : k≠0) (hn : evenNodes n) (h : inSpan S (scaleSigned k n)) :
    inSpan S n := by
  obtain ⟨c,hc,C⟩ := h
  obtain ⟨d,di,D,_⟩ := any_omitted_integral_basis n i hn
  have H := omitted_independence c (scaleCycles k d) i (hc i hi)
    (by rw [scaled_weight,di,Int.mul_zero]) (by rw [scaled_map,C,D])
  refine ⟨d,?_,D⟩
  intro j hj
  have R := congrArg (fun c=>signedWeight c j) H
  rw [hc j hj,scaled_weight] at R
  rcases Int.mul_eq_zero.mp R.symm with h|h
  · exact False.elim (hk h)
  · exact h

#print axioms scaled_map
#print axioms double_even
#print axioms primitive_within_even
#print axioms multiples_support
end LQG.SpinFoam.BulkParity
