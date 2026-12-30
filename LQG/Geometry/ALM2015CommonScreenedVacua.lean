import Lean
/-! Finite certificates for simultaneous kernels of the three published
ALM scalar constraints on a noncoplanar four-ray closed graph. The
physical block identification and rigging are analytical in the note. -/
namespace LQG.Geometry.ALM2015CommonScreenedVacua

/-- The all-ray singlet is stable under operations in the following
restricted sense: if at most two ray factors are disturbed, every
oriented volume triple on distinct rays still contains a spectator. -/
theorem untouchedThird {ι : Type} [DecidableEq ι]
    (i j k x y : ι) (ij : i≠j) (jk : j≠k) (ki : k≠i) :
    (i≠x ∧ i≠y) ∨ (j≠x ∧ j≠y) ∨ (k≠x ∧ k≠y) := by grind

/-- Twice-spin multiplicity after adding m independent physical
fundamental loop endpoints to one old edge of doubled spin a. -/
def mult (a : Nat) : Nat → Nat → Nat
  | 0, j => if j=a then 1 else 0
  | n+1, 0 => mult a n 1
  | n+1, j+1 => mult a n j + mult a n (j+2)

/-- Removing exactly one endpoint of a spin-0 ray leaves twice-spin
one; multiplicity is exactly the same as the child's ray singlet. -/
theorem parentChannel (a n : Nat) :
    mult a (n+1) 0=mult a n 1 := rfl

theorem oneDown (a n j : Nat) (h : 0<mult a n (j+1)) :
    0<mult a (n+1) j := by
  cases j with
  | zero => exact h
  | succ j =>
    have h' : 0<mult a n (j+2) := h
    simp only [mult]; omega

theorem descend (a n j : Nat) (h : 0<mult a n j) :
    0<mult a (n+j) 0 := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    have h' := ih (n+1) (oneDown a n j h)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

theorem twoSteps (a n : Nat) (h : 0<mult a n 0) :
    0<mult a (n+2) 0 := by
  change 0<mult a n 0 + mult a n 2
  omega

/-- Genuine nonzero ray singlet multiplicity for arbitrary old edge
spin and every compatible sufficiently large number of added ends. -/
theorem arbitrarilyLargeOldSpin (a r : Nat) : 0<mult a (a+2*r) 0 := by
  induction r with
  | zero =>
    have h : 0<mult a 0 a := by simp [mult]
    simpa using descend a 0 a h
  | succ r ih =>
    have e : a+2*(r+1)=a+2*r+2 := by omega
    rw [e]
    exact twoSteps a (a+2*r) ih

/-- p and q are the respective independent *actual contact histories*
in disjoint tetrahedral ray pairs; there are p*q top graphs and at most
p+q parent graphs. Each tensor has d available directions. -/
theorem finiteExcess (p q d : Nat) (hp : 3≤p) (hq : 3≤q) (hd : 0<d) :
    (p+q)*d < (p*q)*d := by
  obtain ⟨u, hu⟩ : ∃ u, p=u+3 := ⟨p-3,by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, q=v+3 := ⟨q-3,by omega⟩
  subst p q
  apply Nat.mul_lt_mul_of_pos_right _ hd
  simp [Nat.add_mul,Nat.mul_add]
  omega

def countHistories (m : Nat) := 2*m-1
def topDim (a b m n : Nat) : Nat :=
  (mult a m 0)^2*(mult b n 0)^2

/-- Old fundamental in every direction; three actual source loops
on each of the AB/CD wedges suffice. 400 available top dimensions,
at most 160 parent dimensions, at least 240 common scalar zero modes
at one noncoplanar four-ray star. -/
theorem actualSixLoop : topDim 1 1 3 3=16 ∧ countHistories 3=5 ∧
    (countHistories 3)^2*topDim 1 1 3 3=400 ∧
    2*countHistories 3*topDim 1 1 3 3=160 ∧
    (countHistories 3)^2*topDim 1 1 3 3-
      2*countHistories 3*topDim 1 1 3 3=240 := by decide

/-- Under independent rotations of the old+loop indices in each
singlet ray the four ordinary edges alone are maximally mixed. For
four halves: total ordinary spin 0,1,2 has probabilities 2,9,5 /16,
hence mean ordinary Casimir is 3, although the complete grouped
volume and true Gauss generators annihilate the state identically. -/
theorem ordinaryHalfDistribution :
    mult 0 4 0=2 ∧ mult 0 4 2=3 ∧ mult 0 4 4=1 ∧
    mult 0 4 0+3*mult 0 4 2+5*mult 0 4 4=16 ∧
    2*(3*mult 0 4 2)+6*(5*mult 0 4 4)=3*16 := by decide

/-- Independence of Haar-factor averages of four single old-edge
fluxes gives the full ordinary closure variance, not a dependence
on relative orientations of an assumed classical tetrad. -/
theorem doubledOrdinarySquare (a b : Nat) :
    2*a*(a+2)+2*b*(b+2) = 2*(a*a+2*a+b*b+2*b) := by grind

#print axioms untouchedThird
#print axioms arbitrarilyLargeOldSpin
#print axioms finiteExcess
#print axioms actualSixLoop
#print axioms ordinaryHalfDistribution
end LQG.Geometry.ALM2015CommonScreenedVacua
