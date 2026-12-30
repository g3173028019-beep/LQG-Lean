import LQG.SpinFoam.MelonIntegralCycleLattice

/-! There is exactly one integer relation among the seven simple
cycle generators and all its coefficients are ±1. Omitting ANY
chosen cycle leaves an integral basis of the even-node lattice.
Consequently a partial cycle set is linearly independent until all
seven are included. The same result controls torsion of its quotient,
which is checked separately in MelonCycleTorsion. -/
namespace LQG.SpinFoam.BulkParity

structure SignedCycles where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  deriving DecidableEq, Repr

def signedCycleMap (c : SignedCycles) : SignedLabels :=
  ⟨c.a2+c.a3+c.b1+c.b2,
   c.a1+c.a3+c.b0+c.b2,
   c.a1+c.a2+c.b0+c.b1,
   c.a0+c.a3+c.b0+c.b1,
   c.a0+c.a2+c.b0+c.b2,
   c.a0+c.a1+c.b1+c.b2⟩

def signedWeight (c : SignedCycles) (i : Fin 7) : Int :=
  if i.val=0 then c.a0 else if i.val=1 then c.a1 else if i.val=2 then c.a2
  else if i.val=3 then c.a3 else if i.val=4 then c.b0 else if i.val=5 then c.b1 else c.b2

def cycleGauge (c : SignedCycles) (t : Int) : SignedCycles :=
  ⟨c.a0+t,c.a1+t,c.a2+t,c.a3+t,c.b0-t,c.b1-t,c.b2-t⟩

theorem signed_gauge_invariant (c : SignedCycles) (t : Int) :
    signedCycleMap (cycleGauge c t)=signedCycleMap c := by
  cases c
  unfold signedCycleMap cycleGauge
  dsimp only
  congr 1 <;> omega

theorem signed_map_even (c : SignedCycles) : evenNodes (signedCycleMap c) := by
  unfold evenNodes signedCycleMap
  dsimp only
  omega

theorem seven_cases (i : Fin 7) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 := by omega
  rcases H with h|h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))

theorem only_relation (c d : SignedCycles) (h : signedCycleMap c=signedCycleMap d) :
    d=cycleGauge c (d.a0-c.a0) := by
  cases c
  cases d
  unfold signedCycleMap at h
  dsimp only at h
  injection h with h0 h1 h2 h3 h4 h5
  unfold cycleGauge
  dsimp only
  congr 1 <;> omega

private theorem fin7_v0 : (0:Fin 7).val=0 := rfl
private theorem fin7_v1 : (1:Fin 7).val=1 := rfl
private theorem fin7_v2 : (2:Fin 7).val=2 := rfl
private theorem fin7_v3 : (3:Fin 7).val=3 := rfl
private theorem fin7_v4 : (4:Fin 7).val=4 := rfl
private theorem fin7_v5 : (5:Fin 7).val=5 := rfl
private theorem fin7_v6 : (6:Fin 7).val=6 := rfl

theorem gauge_weight (c : SignedCycles) (t : Int) (i : Fin 7) :
    signedWeight (cycleGauge c t) i =
      if i.val<4 then signedWeight c i+t else signedWeight c i-t := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [signedWeight,cycleGauge,fin7_v0,fin7_v1,fin7_v2,fin7_v3,fin7_v4,fin7_v5,fin7_v6]

theorem omitted_independence (c d : SignedCycles) (i : Fin 7)
    (ca : signedWeight c i=0) (da : signedWeight d i=0)
    (h : signedCycleMap c=signedCycleMap d) : c=d := by
  have E := only_relation c d h
  have T : signedWeight (cycleGauge c (d.a0-c.a0)) i=0 := by rw [←E,da]
  rw [gauge_weight,ca] at T
  have t0 : d.a0-c.a0=0 := by
    split at T <;> omega
  rw [t0] at E
  have H : cycleGauge c 0=c := by cases c;simp [cycleGauge]
  rw [H] at E
  exact E.symm

def extendBasis (c : CycleBasis) : SignedCycles :=
  ⟨c.a0,c.a1,c.a2,c.a3,c.b0,c.b1,0⟩

def normalizeCycle (i : Fin 7) (c : SignedCycles) : SignedCycles :=
  cycleGauge c (if i.val<4 then -(signedWeight c i) else signedWeight c i)

theorem normalized_weight_zero (i : Fin 7) (c : SignedCycles) :
    signedWeight (normalizeCycle i c) i=0 := by
  rw [normalizeCycle,gauge_weight]
  split <;> omega

theorem normalized_map_same (i : Fin 7) (c : SignedCycles) :
    signedCycleMap (normalizeCycle i c)=signedCycleMap c := signed_gauge_invariant _ _

theorem any_omitted_integral_basis (n : SignedLabels) (i : Fin 7) (h : evenNodes n) :
    ∃ c : SignedCycles, signedWeight c i=0 ∧ signedCycleMap c=n ∧
      ∀ d : SignedCycles,signedWeight d i=0→signedCycleMap d=n→d=c := by
  let q:=extendBasis (cycleBasisDecode n)
  have Q : signedCycleMap q=n := by
    have H:=basis_encode_decode n h
    unfold q extendBasis signedCycleMap
    simpa only [Int.add_zero,cycleBasisEncode] using H
  let c:=normalizeCycle i q
  have Z := normalized_weight_zero i q
  have C : signedCycleMap c=n := (normalized_map_same i q).trans Q
  refine ⟨c,Z,C,?_⟩
  intro d hd dmap
  exact omitted_independence d c i hd Z (dmap.trans C.symm)

#print axioms signed_gauge_invariant
#print axioms only_relation
#print axioms omitted_independence
#print axioms any_omitted_integral_basis
end LQG.SpinFoam.BulkParity
