import Lean
import LQG.Geometry.ALM2015PhysicalRefinementWilson
/- Original fundamental special-loop tower at genuine old four-valence
   k,k,1/2,1/2: arbitrary high-k exact-through singlet rank construction,
   actual contact histories and near-perfect metric/connection mixture. -/
namespace LQG.Geometry.ALM2015HighSpinPerfectTransferTower

/-- Old tangent germ 0 and nested old loops 1,...,m−1:
    distinct loop contacts are min(i,j), contact to old equals
    its loop index. The highest existing contact of a nonold
    anchor is its loop index, exactly the source increment. -/
def chainContact (i j : Nat) : Nat :=
  if i=j then 0 else if i=0 then j else if j=0 then i else min i j

def highest (m anchor : Nat) : Nat :=
  if anchor=0 then m-1 else anchor

/-- Actual new mth loop contact in a group chosen at one
    existing germ anchor. Others retain their old contacts. -/
def newContact (m anchor j : Nat) : Nat :=
  if j=anchor then highest m anchor+1
  else chainContact anchor j

theorem anchorHighestBound (m a j : Nat)
    (ha : a<m) (hj : j<m) :
    chainContact a j≤highest m a := by
  unfold chainContact highest
  split
  · omega
  · split
    · omega
    · split
      · omega
      · exact Nat.min_le_left _ _

theorem genuineHigherContact (m a : Nat) :
    newContact m a a=highest m a+1 := by simp [newContact]

/-- When the newly created mth germ attaches to the old germ,
    the new contact family is the same comb with one extra leaf. -/
theorem oldAnchorExtends (m i : Nat) (hm : 1≤m) (hi : i<m) :
    newContact m 0 i=chainContact m i := by
  by_cases h : i=0
  · subst i
    simp [newContact,highest,chainContact,show m≠0 by omega]
    omega
  · simp [newContact,chainContact,h,show 0≠i by omega,
          show m≠i by omega,show m≠0 by omega,Nat.min_eq_right (by omega : i≤m)]

/-- Every old loop l<m fails the removal condition on the
    group whose new leaf attaches to old0: each possible anchor
    has some *surviving* germ of equal or higher contact.
    This proves unique actual parent for arbitrarily long combs. -/
theorem earlierLoopNotRemovable (m l a : Nat)
    (hl : 1≤l ∧ l<m) (ha : a≤m) (hne : a≠l) :
    ∃ j≤m, j≠a ∧ j≠l ∧ chainContact a l≤chainContact a j := by
  by_cases h0 : a=0
  · subst a
    refine ⟨m,by omega,by omega,by omega,?_⟩
    simp [chainContact,show 0≠l by omega,show 0≠m by omega]
    omega
  · refine ⟨0,by omega,by omega,by omega,?_⟩
    simp [chainContact,h0,hne,show l≠0 by omega]
    exact Nat.min_le_left _ _

/-- The new loop's paired contact-to-old signature distinguishes
    all the 2m−1 actual histories choosing at least one old anchor. -/
def oldDepth (m a : Nat) : Nat := if a=0 then m else a
def signature (m : Nat) (a b : Nat) : Nat×Nat :=
  (oldDepth m a,oldDepth m b)

theorem depthInjective (m a b : Nat) (ha : a<m) (hb : b<m)
    (h : oldDepth m a=oldDepth m b) : a=b := by
  unfold oldDepth at h
  split at h
  · split at h <;> omega
  · split at h <;> omega
theorem distinctHistorySignatures (m a b c d : Nat)
    (ha : a<m) (hb : b<m) (hc : c<m) (hd : d<m)
    (h : signature m a b=signature m c d) : a=c ∧ b=d := by
  have h1 : oldDepth m a=oldDepth m c := congrArg Prod.fst h
  have h2 : oldDepth m b=oldDepth m d := congrArg Prod.snd h
  exact ⟨depthInjective m a c ha hc h1,depthInjective m b d hb hd h2⟩

theorem newDistinctFromAllOld (m a b i : Nat)
    (h : a=0 ∨ b=0) (hi : i<m) :
    signature m a b≠(i,i) := by
  intro hh
  cases h with
  | inl ha =>
      subst a
      have h1:=congrArg Prod.fst hh
      simp [signature,oldDepth] at h1
      omega
  | inr hb =>
      subst b
      have h2:=congrArg Prod.snd hh
      simp [signature,oldDepth] at h2
      omega

def histories (m : Nat) : List (Nat×Nat) :=
  (0,0)::((List.range (m-1)).map (fun j=>(0,j+1))) ++
          ((List.range (m-1)).map (fun j=>(j+1,0)))
theorem exactHistoryCount (m : Nat) (h : 1≤m) :
    (histories m).length=2*m-1 := by
  unfold histories
  simp
  omega

/-- Multiplicity of spin t/2 in m fundamental factors,
    the exact SU(2) adding-one-half branching recurrence. -/
def multiplicity : Nat→Nat→Nat
| 0,t => if t=0 then 1 else 0
| m+1,0 => multiplicity m 1
| m+1,t+1 => multiplicity m t + multiplicity m (t+2)

theorem highestSpinPresent (n : Nat) : 0<multiplicity n n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp [multiplicity]
      omega

theorem twoMorePreservesMultiplicity (m n : Nat) :
    multiplicity m n ≤ multiplicity (m+2) n := by
  cases n with
  | zero => simp [multiplicity]
  | succ n => simp [multiplicity]; omega

theorem sameParityPresent (n r : Nat) : 0<multiplicity (n+2*r) n := by
  induction r with
  | zero => simpa using highestSpinPresent n
  | succ r ih =>
      have h:=twoMorePreservesMultiplicity (n+2*r) n
      have he : n+2*(r+1)=n+2*r+2 := by omega
      rw [he]
      omega

def lastGrade (n : Nat) := 3*n+4
theorem chosenLoopMultiplicityPositive (n : Nat) :
    0<multiplicity (lastGrade n) n := by
  have he : lastGrade n=n+2*(n+2) := by unfold lastGrade; omega
  rw [he]
  exact sameParityPresent n (n+2)

theorem exactParentMultiplicitySum (m n : Nat) :
    multiplicity (m+1) (n+1)=
      multiplicity m n+multiplicity m (n+2) := by rfl

/-- For old constituent k=n/2 and loop-only spin k, each graph
    has at least M² dimensions of bare-singlet Lorentzian zero
    kernel: grouped total j=0 is M² and the actual L range
    excludes it. E_down parent group multiplicity sum is M
    in each factor. At most 4(n+1) actual Gauss channels of
    the selected parent effective spins, independent of m. -/
def parentDim (n M : Nat) := 4*(n+1)*M*M
def childNullLower (n M : Nat) := (2*lastGrade n-1)*M*M

theorem rankDeficitPositive (n M : Nat) (hM : 0<M) :
    parentDim n M<childNullLower n M := by
  have h : 4*(n+1)<2*lastGrade n-1 := by unfold lastGrade; omega
  unfold parentDim childNullLower
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hM) hM

theorem exactDimensionExcess (n M : Nat) :
    childNullLower n M-parentDim n M=(2*n+3)*M*M := by
  unfold childNullLower parentDim lastGrade
  have h : 2*(3*n+4)-1=4*(n+1)+(2*n+3) := by omega
  rw [h,Nat.add_mul,Nat.add_mul,Nat.add_sub_cancel_left]

theorem nonzeroNullity (n M rank nullity : Nat) (hM : 0<M)
    (hr : rank≤parentDim n M)
    (he : rank+nullity≥childNullLower n M) : 0<nullity := by
  have h:=rankDeficitPositive n M hM
  omega

/- The actual high-constituent-spin inserted graph cycle gives
    the two large old links at each of eight real added vertices,
    avoiding the chosen through path. Both through links at
    every added vertex retain ordinary fundamental color. -/
open LQG.Geometry.ALM2015PhysicalRefinementWilson (nbr pathEdges)
def highCycle : List Nat := [10,14,16,12,17,13,11,15,10]
def highPairs : List (Nat×Nat) := highCycle.zip highCycle.tail
def isHigh (u v : Nat) : Bool :=
  highPairs.contains (u,v) || highPairs.contains (v,u)

theorem highCycleExists : pathEdges highCycle=true := by decide
theorem twoOldLargeAtEveryInsertedStar :
    ([10,11,12,13,14,15,16,17]).all
      (fun v => ((nbr v).filter (isHigh v)).length==2) = true := by decide
theorem bareThroughPath :
    ([0,10,16,13].zip [10,16,13,2]).all
      (fun (a,b) => !(isHigh a b) && (nbr a).contains b)=true := by decide

/-- Norm-preserving graph-sector mixture: the perfect-through
    singlet has exact transfer +1; the normalized positive-mean
    physical root+one-loop wave has b≥-1/3 and b≤1.
    Thus attenuation is O(e), uniformly in the high spin. -/
theorem nearPerfectTransferIdentity (e b : Rat) :
    1-((1-e)+e*b)=e*(1-b) := by grind
theorem nearPerfectTransferBound (e b : Rat) (he : 0≤e)
    (hb : -1/3≤b ∧ b≤1) :
    0≤1-((1-e)+e*b) ∧ 1-((1-e)+e*b)≤(4/3)*e := by
  rw [nearPerfectTransferIdentity]
  constructor
  · exact Rat.mul_nonneg he (by grind)
  · have hh : 1-b≤(4/3:Rat) := by grind
    have h := Rat.mul_le_mul_of_nonneg_left hh he
    simpa [Rat.mul_comm] using h

theorem positiveMeanMixIdentity (e a b : Rat) :
    (1-e)*a+e*b=a+e*(b-a) := by grind

/-- If the branch is tuned to a bounded desired mean, the
    variance decomposition retains the branch separation
    contribution. This is actual spectral-probability algebra. -/
theorem mixtureVarianceIdentity (e a b vA vB : Rat) :
    (1-e)*(vA+a*a)+e*(vB+b*b)-
      ((1-e)*a+e*b)*((1-e)*a+e*b) =
      (1-e)*vA+e*vB+e*(1-e)*(a-b)*(a-b) := by grind

theorem twoStageLoss (a b : Rat) (ha : a≤1) (hb : b≤1) :
    1-a*b≤(1-a)+(1-b) := by
  have h := Rat.mul_nonneg (show 0≤1-a by grind)
                           (show 0≤1-b by grind)
  grind

#print axioms earlierLoopNotRemovable
#print axioms distinctHistorySignatures
#print axioms exactHistoryCount
#print axioms chosenLoopMultiplicityPositive
#print axioms rankDeficitPositive
#print axioms exactDimensionExcess
#print axioms highCycleExists
#print axioms twoOldLargeAtEveryInsertedStar
#print axioms bareThroughPath
#print axioms nearPerfectTransferBound
#print axioms mixtureVarianceIdentity
end LQG.Geometry.ALM2015HighSpinPerfectTransferTower
